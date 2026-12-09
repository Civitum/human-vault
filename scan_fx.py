#!/usr/bin/env python3
"""
scan_fx.py — одноразовый инструмент поиска фраз в выпусках альманаха «ФантХабар».

Что делает:
  * разбирает выпуски (PDF) с двухколоночной вёрсткой,
  * ищет фразы из списка (файл phrases.txt),
  * ищет «супер-сигналы» «не просто X — это/а Y» (файл super_signals_data.txt),
  * для каждого совпадения строит окружающую цитату (±N знаков, метки pages),
  * определяет статью (заголовок раздела) и автора (жирная короткая строка
    в конце записи, выровненная по правому краю колонки),
  * сохраняет удобный HTML-отчёт (+ отчёт в JSON для дальнейшего использования).

Запуск:  python3 scan_fx.py [папка_с_pdf] [файл_фраз] [html_отчёт] [файл_супер-сигналов]
По умолчанию: phantabar phrases.txt report.html super_signals_data.txt

Зависимости: pip install pymupdf
"""

import pymupdf  # PyMuPDF
import re, sys, os, json, csv, math, bisect, html as htmlmod

# ------------------------------------------------------------- настройки
CONTEXT_BEFORE = 350     # знаков до фразы в цитате
CONTEXT_AFTER  = 700     # знаков после фразы в цитате
SKIP_FIRST_PAGES = 2     # пропускаем обложку и оглавление (стр. 1-2)

HDR_MIN_SIZE = 13.5          # заголовок статьи: жирный текст крупнее этого
AUTH_MIN, AUTH_MAX = 10.8, 13.5  # автор: жирный текст этого диапазона кегля
ENTR_MIN, ENTR_MAX = 11.0, 13.5  # подзаголовок записи: жирный, слева
MRG_FACTOR = 1.8            # порог слияния строк заголовка (в кеглях)
AUTH_GAP_LEFT = 40          # отступ слева от колонки (выравнивание вправо)
AUTH_GAP_RIGHT = 35         # близость к правому краю колонки
AUTH_MAX_LEN = 60
ENTR_MAX_LEN = 60

# раздел, по которому ведётся анализ; все остальные разделы выпуска исключаются
SECTION_TITLE = 'голоса из сетей'   # заголовок нужного раздела (сравнивается в нижнем регистре)
SECTION_TERMINATOR = 'источник'     # маркер завершающего раздела «Источники», закрывающий нужный раздел

# вес фразы и агрегация анализа
WEIGHT_SCALE = 100           # веса приходят в диапазоне 0..99
DEFAULT_WEIGHT = 50          # вес по умолчанию: нейтрально (лог-оддсы 0)
REPEAT_CAP = 3               # насыщение повторов одной фразы в тексте
WINDOW_MONTHS = 6            # окно агрегации: полгода по умолчанию
FIRST_YEAR = 2024            # выпуск №1 = январь 2024, далее ежемесячно

# оценка «слоп-подобности» текста/автора (аддитивно, в лог-оддсах)
LEN_REF = 3500.0             # опорная длина текста: за длину сверх неё сигнал «разбавляется»
CHAR_REF = 20000.0           # опорный объём автора за окно для нормировки на плодовитость
SUPER_LOGIT = 6.0            # супер-сигнал «не просто X — это/а Y»: сильнее любой фразы

# ------------------------------------------------------------- текстовые утилиты
def normalize_line(t):
    """Чистка символов строки (длина не меняется — важны координаты совпадений)."""
    t = t.replace('\u00ad', '').replace('\u00a0', ' ').replace('\u200b', '')
    return t.replace('χ', 'Х')  # греческая хи в слове «ХАБАР»


def norm(s):
    """Нормализация для поиска: нижний регистр, ё->е, переносы строк = пробел."""
    return s.lower().replace('ё', 'е').replace('\n', ' ')

# ------------------------------------------------------------- извлечение строк страницы
def page_lines(page):
    """Делит страницу на колонки L/R; отбрасывает шапку журнала и номер страницы."""
    W = page.rect.width
    mid = W / 2
    cols = {'L': [], 'R': []}
    widths = {'L': 0.0, 'R': 0.0}
    for blk in page.get_text('dict')['blocks']:
        if blk.get('type') != 0:
            continue
        for ln in blk['lines']:
            spans = [s for s in ln['spans'] if s['text'].strip()]
            if not spans:
                continue
            text = ''.join(s['text'] for s in sorted(spans, key=lambda s: s['bbox'][0]))
            x0 = min(s['bbox'][0] for s in spans)
            x1 = max(s['bbox'][2] for s in spans)
            y  = min(s['bbox'][1] for s in spans)
            sz = max(s['size'] for s in spans)
            bold = any(s['flags'] & 16 for s in spans)
            t = text.strip()
            if not t:
                continue
            # шапка журнала (крупный жирный текст в верхней полосе страницы)
            if y < 62 and sz >= 14:
                continue
            # номер страницы вверху справа
            if sz >= 16 and y < 70 and x0 > W - 130 and re.fullmatch(r'\d{1,3}', t):
                continue
            c = 'L' if (x0 + x1) / 2 <= mid else 'R'
            cols[c].append((y, x0, x1, sz, bold, normalize_line(t)))
            widths[c] = max(widths[c], x1)
    for c in ('L', 'R'):
        cols[c].sort(key=lambda r: r[0])
    return cols, widths


def uppercase_ratio(t):
    letters = [ch for ch in t if ch.isalpha()]
    if not letters:
        return 0.0
    return sum(1 for ch in letters if ch.isupper()) / len(letters)

# ------------------------------------------------------------- модель
class Segment:
    __slots__ = ('page', 'col', 'text')
    def __init__(self, page, col, text):
        self.page, self.col, self.text = page, col, text


class Event:
    __slots__ = ('type', 'seg', 'pos', 'end', 'text', 'y', 'size')
    def __init__(self, type_, seg, pos, end, text, y, size):
        self.type, self.seg, self.pos, self.end = type_, seg, pos, end
        self.text, self.y, self.size = text, y, size


# ------------------------------------------------------------- классификация строк
def classify_line(y, x0, x1, size, bold, text, col_left, col_right):
    """HEAD — заголовок раздела, ENTR — подзаголовок записи, AUTH — автор, None."""
    if not bold:
        return None
    if size >= HDR_MIN_SIZE:
        return 'HEAD'
    gap_left = x0 - col_left
    # автор: жирный, короткий, прижатый к правому краю колонки
    if AUTH_MIN <= size < AUTH_MAX and len(text) <= AUTH_MAX_LEN \
            and gap_left > AUTH_GAP_LEFT and (col_right - x1) < AUTH_GAP_RIGHT:
        return 'AUTH'
    # заголовок, набранный КАПСОМ мелким кеглем (только слева, не автор и не служебное)
    if 11.5 <= size < HDR_MIN_SIZE and len(text) <= 80 and gap_left <= AUTH_GAP_LEFT \
            and uppercase_ratio(text) >= 0.5 and '(' not in text and '[' not in text:
        return 'HEAD'
    # подзаголовок записи: жирный, короткий, слева
    if ENTR_MIN <= size < ENTR_MAX and len(text) <= ENTR_MAX_LEN and gap_left <= 40:
        if '[' in text or '(' in text or text.startswith('/'):
            return None
        if re.match(r'^\d+\s+(год|года|годы|лет)\b', text):       # «100 лет назад …»
            return None
        if re.match(r'^\d{2,4}\s*[-–—]\s*\d{2,4}', text):         # диапазон дат
            return None
        return 'ENTR'
    return None


# ------------------------------------------------------------- разбор одного выпуска
def issue_banner(doc):
    """Собирает текст шапки журнала (ФАНТ-ХАБАР ГОД №) со стр. 2-3."""
    for pno in range(1, min(3, len(doc))):
        d = doc[pno].get_text('dict')
        W = doc[pno].rect.width
        parts = []
        for blk in d['blocks']:
            if blk.get('type') != 0:
                continue
            for ln in blk['lines']:
                for s in ln['spans']:
                    x0 = s['bbox'][0]
                    t = s['text'].strip()
                    # номер страницы вверху справа — не часть шапки
                    if x0 > W - 130 and re.fullmatch(r'\d{1,3}', t):
                        continue
                    if s['size'] >= 14 and s['bbox'][1] < 70 and t:
                        parts.append((x0, normalize_line(t)))
        if parts:
            parts.sort()
            raw = ' '.join(p for _, p in parts)
            if re.search(r'\d{4}\s+\d{1,3}', raw):
                return ' '.join(raw.split())
    return ''


def analyze_pdf(path):
    """Возвращает: сегменты (колонки страниц), текст для поиска, события."""
    doc = pymupdf.open(path)
    banner = issue_banner(doc)
    segments, events = [], []

    for pno in range(SKIP_FIRST_PAGES, len(doc)):
        cols, widths = page_lines(doc[pno])
        for c in ('L', 'R'):
            lines = cols[c]
            if not lines:
                continue
            col_left = min(r[1] for r in lines)
            col_right = widths[c]

            # текст колонки: строки через \n + склейка переносов слов
            texts, line_off, off = [], [], 0
            for i, (y, x0, x1, sz, bold, t) in enumerate(lines):
                if i == 0:
                    texts.append(t)
                elif texts[-1].endswith('-') and t and t[0].islower():
                    texts[-1] = texts[-1][:-1]   # «перенос-слова» -> слитно
                    off -= 1
                    texts.append(t)
                else:
                    texts.append('\n')
                    off += 1
                    texts.append(t)
                line_off.append(off)
                off += len(t)

            seg_text = ''.join(texts)
            segments.append(Segment(pno + 1, c, seg_text))

            # события по строкам: текст берём из склеенного потока (без переносов слов)
            for i, (y, x0, x1, sz, bold, t) in enumerate(lines):
                ev = classify_line(y, x0, x1, sz, bold, t, col_left, col_right)
                if ev:
                    end = line_off[i + 1] if i + 1 < len(line_off) else len(seg_text)
                    stext = seg_text[line_off[i]:end]
                    events.append(Event(ev, len(segments) - 1, line_off[i], end, stext, y, sz))

    # слияние многострочных заголовков / подзаголовков / авторов
    events.sort(key=lambda e: (e.seg, e.pos))
    merged = []
    for e in events:
        if merged and merged[-1].seg == e.seg:
            prev = merged[-1]
            same_grp = (prev.type == e.type) or \
                       (prev.type == 'HEAD' and e.type == 'ENTR' and e.text and e.text[0].islower())
            if same_grp and (e.y - prev.y) < MRG_FACTOR * prev.size:
                prev.end = e.end             # расширяем диапазон строк
                prev.size = max(prev.size, e.size)
                prev.y = e.y                 # следующая строка сравнивается с последней
                continue
        merged.append(e)
    # окончательный текст события = непрерывный срез сегмента (переносы слов уже склеены)
    for e in merged:
        sg = segments[e.seg].text
        e.text = ' '.join(sg[e.pos:e.end].split())
        e.pos = min(e.pos, e.end)

    # общий поток текста для поиска и префиксы сегментов
    prefix, acc = [], 0
    for sg in segments:
        prefix.append(acc)
        acc += len(sg.text) + 1          # сегменты соединяем '\n'
    for e in merged:
        e.pos = prefix[e.seg] + e.pos    # позиции событий в координатах потока

    search = '\n'.join(sg.text for sg in segments)

    # границы нужного раздела (например, «Голоса из Сетей») — анализируется только он.
    # Раздел открывается своим заголовком HEAD и закрывается следующим HEAD-терминатором
    # («Источники»). Галереи художников («Художник …», «***» и т.п.) внутри раздела его
    # не прерывают — они не содержат маркер терминатора.
    heads = [e for e in merged if e.type == 'HEAD']
    section = None
    for i, e in enumerate(heads):
        if norm(e.text).startswith(SECTION_TITLE):
            sec_end = len(search)
            for e2 in heads[i + 1:]:
                if SECTION_TERMINATOR in norm(e2.text):
                    sec_end = e2.pos
                    break
            section = {'start': e.pos, 'end': sec_end, 'title': e.text}
            break

    # записи (тексты) между границами раздела/подзаголовка/автора:
    # каждая запись закрывается своим AUTH (если есть), поэтому автор = следующая граница-AUTH
    bounds = [e for e in merged if e.type in ('HEAD', 'ENTR', 'AUTH')]
    bounds.sort(key=lambda e: e.pos)
    entries = []
    for i, b in enumerate(bounds):
        start = b.pos
        end = bounds[i + 1].pos if i + 1 < len(bounds) else len(search)
        author = bounds[i + 1].text if (i + 1 < len(bounds) and bounds[i + 1].type == 'AUTH') else ''
        entries.append({'start': start, 'end': end, 'len': end - start,
                        'author': author,
                        'header': b.text if b.type in ('HEAD', 'ENTR') else ''})

    # оставляем только записи внутри нужного раздела (вне его — не анализируем)
    if section:
        entries = [en for en in entries
                   if en['start'] >= section['start'] and en['end'] <= section['end']]
    else:
        entries = []

    return {
        'file': os.path.basename(path),
        'banner': banner,
        'segments': segments,
        'prefix': prefix,
        'search': search,
        'search_norm': norm(search),
        'events': merged,
        'entries': entries,
        'section': section,
        'pages': len(doc),
    }

# ------------------------------------------------------------- атрибуция и цитаты
def attribute(inv, pos):
    """Для позиции совпадения: раздел, подзаголовок записи, автор."""
    events = inv['events']
    last_head = last_entr = None
    for e in events:
        if e.pos > pos:
            break
        if e.type == 'HEAD':
            last_head = e
        elif e.type == 'ENTR':
            last_entr = e
    bounds = [e.pos for e in events if e.type in ('HEAD', 'ENTR', 'AUTH')]
    seg_start = max((p for p in bounds if p <= pos), default=-1)
    seg_end = min((p for p in bounds if p > pos), default=10**18)
    author = ''
    for e in events:
        if e.type == 'AUTH' and seg_start <= e.pos <= seg_end:
            author = e.text
    return {
        'section': last_head.text if last_head else '',
        'entry': last_entr.text if last_entr else '',
        'author': author,
    }


def quote_pieces(inv, start, end):
    """Цитата вокруг совпадения; список кусков с метками страниц/колонок."""
    text = inv['search']
    n = len(text)
    q_start = max(0, start - CONTEXT_BEFORE)
    q_end = min(n, end + CONTEXT_AFTER)
    while q_start < start and text[q_start] not in ' \n':
        q_start += 1
    while q_end > end and text[q_end - 1] not in ' \n':
        q_end -= 1
    pref = inv['prefix']
    pieces = []
    for i, sg in enumerate(inv['segments']):
        s0 = max(q_start, pref[i])
        s1 = min(q_end, pref[i] + len(sg.text))
        if s0 < s1:
            pieces.append({'page': sg.page, 'col': sg.col,
                           'g0': s0, 'g1': s1,
                           'text': sg.text[s0 - pref[i]: s1 - pref[i]]})
    return pieces


def find_hits(inv, pattern):
    return [(m.start(), m.end()) for m in pattern.finditer(inv['search_norm'])]


# ------------------------------------------------------------- супер-сигналы
SUPER_RE = re.compile(
    r'(?:это\s+(?:уже\s+)?)?не\s+просто\s+'
    r'(?P<left>[^.!?\n]{1,140}?)'
    r'(?:\s*[—–-]\s*|\s*,\s*)(?:это|а)\s*(?:уже\s+)?'
    r'(?P<right>[^.!?\n]{1,220}?)'
    r'(?=[.!?\n]|$)'
)


def load_super_signals(path):
    """Читает файл супер-сигналов: секции [left]/[right] со списками фрагментов.

    Возвращает (левые, правые) — списки пар (подпись, регэксп).
    Строка без «re:» компилируется как \\b<фрагмент>\\w* (словоформы), её текст —
    подпись; строка с «re:» компилируется как есть.
    """
    left, right, cur = [], [], None
    with open(path, encoding='utf-8') as f:
        for line in f:
            line = line.strip()
            if not line or line.startswith('#'):
                continue
            if line.startswith('[') and line.endswith(']'):
                name = line[1:-1].strip().lower()
                cur = left if name == 'left' else (right if name == 'right' else None)
                continue
            if cur is None:
                continue
            raw = ' '.join(line.split())
            if raw[:3].lower() == 're:':
                frag, label = raw[3:], raw[3:]
            else:
                frag = r'\b' + re.escape(norm(raw)) + r'\w*'
                label = norm(raw)
            cur.append((label, re.compile(frag)))
    return left, right


def super_matches(text, left_terms, right_terms):
    """Супер-сигналы: «не просто X — это/а Y», где X из левого списка, Y из правого.

    Возвращает список (start, end, левый_текст, правый_текст, лев_подпись, прав_подпись).
    """
    res = []
    for m in SUPER_RE.finditer(text):
        ls, rs = m.group('left'), m.group('right')
        lname = next((name for name, rx in left_terms if rx.search(ls)), None)
        rname = next((name for name, rx in right_terms if rx.search(rs)), None)
        if lname and rname:
            res.append((m.start(), m.end(),
                        ' '.join(ls.split()), ' '.join(rs.split()), lname, rname))
    return res

# ------------------------------------------------------------- вспомогательные
def esc(s):
    return htmlmod.escape(s, quote=False)


def issue_label(banner, fname):
    if banner:
        m = re.search(r'(\d{4})\s+(\d{1,3})', banner)
        if m:
            return f'ФантХабар, вып. {m.group(2)} ({m.group(1)})'
    return fname


def norm_phrase(p):
    return norm(' '.join(p.split()))


def parse_phrase(line):
    """Разбор строки списка: [w:NN ]re:шаблон  ->  (вес 0..99, шаблон, это_регулярка).

    Примеры:  «w:95 re:и\\s+вот...»  /  «w:90re:ключевой...»  /  «re:самое интересное впереди».
    Без веса используется DEFAULT_WEIGHT.
    """
    weight = DEFAULT_WEIGHT
    m = re.match(r'^w:(\d{1,2})\s*', line, re.I)
    if m:
        weight = max(0, min(99, int(m.group(1))))
        line = line[m.end():].lstrip()
    is_regex = line[:3].lower() == 're:'
    if is_regex:
        line = line[3:]
    return weight, line, is_regex


def sigmoid(x):
    """Логистическая функция R -> (0,1) без переполнений."""
    if x >= 0:
        z = math.exp(-x)
        return 1.0 / (1.0 + z)
    z = math.exp(x)
    return z / (1.0 + z)


def logit_w(w):
    """Вес фразы (0..99) -> лог-оддсы свидетельства ln(w/(100-w)).

    w=50 — нейтрально (0); w>50 — свидетельство в пользу «слопа», w<50 — против.
    """
    p = min(max(w, 1), 99) / float(WEIGHT_SCALE)
    return math.log(p / (1.0 - p))


def dedup_hits(hits):
    """Схлопывает перекрывающиеся совпадения (синонимы-дубли регэкспов) в одно.

    Совпадения одного текста, чьи диапазоны пересекаются, считаются одним
    наблюдением; в кластере остаётся максимальный вес (при равенстве — первое).
    """
    hs = sorted(hits, key=lambda h: (h['ms'], h['me']))
    clusters = []
    for h in hs:
        if clusters and h['ms'] < clusters[-1]['me']:
            c = clusters[-1]
            c['me'] = max(c['me'], h['me'])
            if h['weight'] > c['weight']:
                c.update(weight=h['weight'], source=h['source'],
                         pattern=h['pattern'], first_page=h['first_page'],
                         super=h.get('super', False))
        else:
            clusters.append({'ms': h['ms'], 'me': h['me'], 'weight': h['weight'],
                             'source': h['source'], 'pattern': h['pattern'],
                             'first_page': h['first_page'],
                             'super': h.get('super', False)})
    return clusters


def _window_of(dt, window_months):
    """Ключ временного окна для окна произвольной длины в месяцах.

    Напр. 3 → квартал («2024-Q1»), 6 → полугодие («2024-H1»), 12 → год («2024-Y1»).
    """
    win = (dt['month'] - 1) // window_months + 1
    tag = {3: 'Q', 6: 'H', 12: 'Y'}.get(window_months, 'W')
    return {'window': f"{dt['year']}-{tag}{win}",
            'window_index': win,
            'window_start': (win - 1) * window_months + 1}


def issue_date(inv):
    """Дата выпуска: №1 = январь FIRST_YEAR, далее ежемесячно (12 номеров в год)."""
    num = 0
    m = re.search(r'(\d{1,3})', os.path.splitext(inv['file'])[0])
    if m:
        num = int(m.group(1))
    mb = re.search(r'(\d{4})\s+(\d{1,3})', inv.get('banner', '') or '')
    if mb:
        num = int(mb.group(2))
    if num >= 1:
        year = FIRST_YEAR + (num - 1) // 12
        month = (num - 1) % 12 + 1
    else:
        year, month = FIRST_YEAR, 1
    wk = _window_of({'year': year, 'month': month}, WINDOW_MONTHS)
    return {'num': num, 'year': year, 'month': month, **wk}


def text_evidence(length, occurrences):
    """Свидетельство одного текста в лог-оддсах (может быть отрицательным).

    occurrences — список (лог-оддсы_фразы, число_повторов) уже дедуплицированных
    фраз. Каждый повтор (до REPEAT_CAP) складывается; длинный текст «разбавляет»
    сигнал — вычитается ln(1 + length/LEN_REF).
    """
    ev = 0.0
    for lg, cnt in occurrences:
        ev += lg * min(cnt, REPEAT_CAP)
    ev -= math.log1p(length / LEN_REF)
    return ev


def build_summary(hits, issues, window_months=WINDOW_MONTHS):
    """Сводка по автору × временному окну.

    Оценка строится аддитивно в лог-оддсах (без нетривиального «плато» наверху):
      1. совпадение относится к своей записи (тексту) с объёмом в символах;
      2. перекрывающиеся совпадения внутри текста дедуплицируются (dedup_hits);
      3. свидетельство текста = Σ logit(вес_i) за каждый повтор (до REPEAT_CAP)
         минус разбавление ln(1 + длина/LEN_REF);
      4. свидетельство ячейки = Σ свидетельств текстов минус нормировка
         на объём автора ln(1 + суммарные_символы/CHAR_REF);
      5. score = сигмойд(свидетельство ячейки) ∈ (0,1); 0.5 — граница «нейтрально».
    """
    finfo = {inv['file']: (inv, issue_date(inv)) for inv in issues}
    hits_by_file = {}
    for h in hits:
        hits_by_file.setdefault(h['issue_file'], []).append(h)
    for fn in hits_by_file:
        hits_by_file[fn].sort(key=lambda h: h['ms'])
    groups = {}
    for fn, (inv, dt) in finfo.items():
        hs = hits_by_file.get(fn, [])
        starts = [h['ms'] for h in hs]
        for e in inv['entries']:
            author = (e['author'] or '').strip() or '(без автора)'
            wk = _window_of(dt, window_months)
            g = groups.setdefault((author, wk['window']), {
                'year': dt['year'], 'window_index': wk['window_index'],
                'window_start': wk['window_start'], 'texts': []})
            i = bisect.bisect_left(starts, e['start'])
            j = bisect.bisect_left(starts, e['end'])
            g['texts'].append({'len': e['len'], 'issue': fn, 'hits': hs[i:j]})

    cells = []
    for (author, window) in sorted(groups.keys()):
        g = groups[(author, window)]
        ev_texts = 0.0
        for t in g['texts']:
            if not t['hits']:
                continue
            clusters = dedup_hits(t['hits'])
            ph = {}
            for c in clusters:
                d = ph.setdefault(c['source'], {'pattern': c['pattern'], 'weight': c['weight'],
                                                'super': c['super'], 'count': 0})
                d['count'] += 1
            distinct = len(ph)
            occ = sum(d['count'] for d in ph.values())
            ev = text_evidence(t['len'], [(SUPER_LOGIT if d['super'] else logit_w(d['weight']),
                                           d['count']) for d in ph.values()])
            t.update({'evidence': ev, 'phrase_prob': sigmoid(ev),
                      'distinct': distinct, 'matches': occ})
            ev_texts += ev

        matched = [t for t in g['texts'] if t['hits']]
        if not matched:
            continue
        total_chars = sum(t['len'] for t in g['texts'])
        ev_cell = ev_texts - math.log1p(total_chars / CHAR_REF)
        score = sigmoid(ev_cell)

        ph_all = {}
        for t in g['texts']:
            for c in dedup_hits(t['hits']):
                d = ph_all.setdefault(c['source'], {'pattern': c['pattern'], 'weight': c['weight'],
                                                    'super': c['super'], 'count': 0,
                                                    'pages': [], 'issues': set()})
                d['count'] += 1
                if c['first_page']:
                    d['pages'].append(c['first_page'])
                d['issues'].add(t['issue'])
        detail = [{'pattern': d['pattern'], 'weight': d['weight'], 'super': d['super'],
                   'count': d['count'], 'pages': sorted(d['pages']), 'issues': sorted(d['issues'])}
                  for d in ph_all.values()]
        detail.sort(key=lambda x: (-x['weight'], -x['count']))
        cells.append({
            'author': author, 'window': window, 'year': g['year'],
            'window_index': g['window_index'], 'window_start': g['window_start'],
            'score': round(score, 4), 'score_pct': round(score * 100, 1),
            'evidence': round(ev_cell, 3),
            'matches': sum(d['count'] for d in ph_all.values()),
            'distinct_phrases': len(ph_all),
            'matched_texts': len(matched),
            'matched_chars': sum(t['len'] for t in matched),
            'total_texts': len(g['texts']),
            'total_chars': total_chars,
            'phrases': detail,
            'texts': [{'issue': t['issue'], 'len': t['len'], 'matches': t['matches'],
                       'distinct': t['distinct'],
                       'evidence': round(t['evidence'], 3),
                       'phrase_prob': round(t['phrase_prob'], 4),
                       'patterns': sorted({h['pattern'] for h in t['hits']})}
                      for t in matched],
        })
    cells.sort(key=lambda c: (-c['score'], c['author']))
    return {
        'meta': {
            'formula': 'score = сигмойд( Σ лог-оддс фраз − разбавление по длине текста '
                       '− нормировка на объём автора ); вес w:NN ∈ 0..99, w=50 — нейтрально',
            'weight_scale': '0..99; logit = ln(вес/(100-вес))',
            'default_weight': DEFAULT_WEIGHT,
            'repeat_cap': REPEAT_CAP,
            'window_months': window_months,
            'len_ref': LEN_REF,
            'char_ref': CHAR_REF,
            'windows': sorted({w for _, w in groups.keys()}),
            'authors': sorted({a for a, _ in groups.keys()}),
            'issues': sorted({h['issue_file'] for h in hits}),
            'total_matches': len(hits), 'total_cells': len(cells),
        },
        'cells': cells,
    }


def _dump_summary(summary, base, suffix):
    """Пишет сводку в JSON и CSV рядом с base (например, base+'.summary.json')."""
    with open(base + suffix + '.json', 'w', encoding='utf-8') as f:
        json.dump(summary, f, ensure_ascii=False, indent=1)
    with open(base + suffix + '.csv', 'w', encoding='utf-8', newline='') as f:
        w = csv.writer(f)
        w.writerow(['author', 'window', 'year', 'window_index', 'score', 'score_pct',
                    'evidence', 'matches', 'distinct_phrases', 'matched_texts',
                    'matched_chars', 'total_texts', 'total_chars', 'top_phrase'])
        for c in summary['cells']:
            w.writerow([c['author'], c['window'], c['year'], c['window_index'],
                        c['score'], c['score_pct'], c['evidence'],
                        c['matches'], c['distinct_phrases'],
                        c['matched_texts'], c['matched_chars'],
                        c['total_texts'], c['total_chars'],
                        c['phrases'][0]['pattern'] if c['phrases'] else ''])


# ------------------------------------------------------------- основной цикл
def main():
    pdf_dir = sys.argv[1] if len(sys.argv) > 1 else 'phantabar'
    phrases_file = sys.argv[2] if len(sys.argv) > 2 else 'phrases.txt'
    out_html = sys.argv[3] if len(sys.argv) > 3 else 'report.html'
    super_file = sys.argv[4] if len(sys.argv) > 4 else 'super_signals_data.txt'

    if not os.path.exists(pdf_dir):
        sys.exit(f'Папка с PDF не найдена: {pdf_dir}')

    entries = []
    with open(phrases_file, encoding='utf-8') as f:
        for line in f:
            line = line.strip()
            if not line or line.startswith('#'):
                continue
            weight, pat, is_regex = parse_phrase(line)
            rx = re.compile(pat) if is_regex else re.compile(re.escape(norm_phrase(pat)))
            entries.append({'source': line, 'weight': weight, 'pattern': pat,
                            'is_regex': is_regex, 're': rx})
    if not entries:
        sys.exit('Список фраз пуст. Формат строки: [w:NN ]re:РЕГУЛЯРКА, вес 0..99 опционален.')

    # супер-сигналы (самый сильный тип) — отдельный файл данных, не phrases.txt
    super_entries, left_rx, right_rx = [], [], []
    if os.path.exists(super_file):
        left_rx, right_rx = load_super_signals(super_file)
        if left_rx and right_rx:
            super_entries.append({
                'source': 'SUPER',
                'weight': 99,
                'pattern': 'супер-сигнал: «не просто X — это/а Y» (обыденное → грандиозное/катастрофическое)',
                'is_regex': False, 're': None,
            })
    else:
        print(f'  файл супер-сигналов не найден: {super_file}', file=sys.stderr)

    files = [f for f in os.listdir(pdf_dir) if f.lower().endswith('.pdf')]
    files.sort(key=lambda f: int(re.match(r'(\d+)', f).group(1)) if re.match(r'(\d+)', f) else 0)

    issues = []
    for fn in files:
        path = os.path.join(pdf_dir, fn)
        try:
            inv = analyze_pdf(path)
        except Exception as ex:
            print(f'  пропуск {fn}: {ex}', file=sys.stderr)
            continue
        issues.append(inv)
        if not inv['section']:
            print(f'  предупреждение: раздел «{SECTION_TITLE}» не найден в {fn}', file=sys.stderr)
        print(f'{fn}: страниц={inv["pages"]} заголовков='
              f'{sum(1 for e in inv["events"] if e.type == "HEAD")} '
              f'авторов={sum(1 for e in inv["events"] if e.type == "AUTH")} '
              f'подзаголовков={sum(1 for e in inv["events"] if e.type == "ENTR")} '
              f'записей_в_разделе={len(inv["entries"])}')

    all_hits = []
    for inv in issues:
        dt = issue_date(inv)
        for ei, e in enumerate(entries):
            for ms, me in find_hits(inv, e['re']):
                # учитываем только совпадения внутри нужного раздела
                if not inv['section'] or not (inv['section']['start'] <= ms < inv['section']['end']):
                    continue
                at = attribute(inv, ms)
                pieces = quote_pieces(inv, ms, me)
                all_hits.append({
                    'idx': ei, 'source': e['source'], 'pattern': e['pattern'],
                    'weight': e['weight'],
                    'issue_file': inv['file'],
                    'issue_label': issue_label(inv['banner'], inv['file']),
                    'year': dt['year'], 'month': dt['month'],
                    'window_index': dt['window_index'], 'window_start': dt['window_start'],
                    'window': dt['window'],
                    'ms': ms, 'me': me,
                    'first_page': pieces[0]['page'] if pieces else None,
                    'pieces': pieces, **at,
                })
        # супер-сигналы «не просто X — это/а Y»
        for sup_i, sup in enumerate(super_entries):
            for ms, me, ls, rs, ln, rn in super_matches(inv['search_norm'], left_rx, right_rx):
                if not inv['section'] or not (inv['section']['start'] <= ms < inv['section']['end']):
                    continue
                at = attribute(inv, ms)
                pieces = quote_pieces(inv, ms, me)
                all_hits.append({
                    'idx': len(entries) + sup_i,
                    'source': f'SUPER: {ln} → {rn}',
                    'pattern': f'не просто «{ls}» — это «{rs}»',
                    'weight': sup['weight'], 'super': True,
                    'issue_file': inv['file'],
                    'issue_label': issue_label(inv['banner'], inv['file']),
                    'year': dt['year'], 'month': dt['month'],
                    'window_index': dt['window_index'], 'window_start': dt['window_start'],
                    'window': dt['window'],
                    'ms': ms, 'me': me,
                    'first_page': pieces[0]['page'] if pieces else None,
                    'pieces': pieces, **at,
                })

    render_entries = entries + super_entries
    hit_groups = {i: [] for i in range(len(render_entries))}
    for h in all_hits:
        hit_groups[h['idx']].append(h)

    base = os.path.splitext(out_html)[0]
    meta = {'files': len(issues), 'issues': [i['file'] for i in issues]}
    with open(out_html, 'w', encoding='utf-8') as f:
        f.write(render_html(render_entries, hit_groups, meta))

    with open(base + '.json', 'w', encoding='utf-8') as f:
        json.dump([{'phrase': h['pattern'], 'weight': h['weight'], 'issue': h['issue_file'],
                    'window': h['window'], 'page': h['first_page'], 'section': h['section'],
                    'entry': h['entry'], 'author': h['author'],
                    'quote': '\n'.join(pc['text'] for pc in h['pieces'])}
                   for h in all_hits], f, ensure_ascii=False, indent=1)

    with open(base + '_authors.html', 'w', encoding='utf-8') as f:
        f.write(render_authors(all_hits, issues))

    with open(base + '_quarters.html', 'w', encoding='utf-8') as f:
        f.write(render_quarters(all_hits, issues))

    with open(base + '_authors.txt', 'w', encoding='utf-8') as f:
        f.write(render_authors_brief(all_hits, issues))

    with open(base + '_authors_brief.html', 'w', encoding='utf-8') as f:
        f.write(render_authors_brief_html(all_hits, issues, pdf_dir, base + '_authors_brief.html'))

    summary = build_summary(all_hits, issues)
    _dump_summary(summary, base, '.summary')
    qsummary = build_summary(all_hits, issues, window_months=3)
    _dump_summary(qsummary, base, '.summary_quarters')

    print(f'\nГотово: {out_html} (+{base}.json)')
    print(f'По авторам: {base}_authors.html')
    print(f'По кварталам: {base}_quarters.html')
    print(f'Кратко по авторам (текст): {base}_authors.txt')
    print(f'Кратко по авторам (HTML): {base}_authors_brief.html')
    print(f'Сводка: {base}.summary.json, {base}.summary.csv')
    print(f'Сводка по кварталам: {base}.summary_quarters.json, {base}.summary_quarters.csv')
    print(f'Ячеек (автор×окно): {len(summary["cells"])}, совпадений: {len(all_hits)}')
    print(f'Ячеек (автор×квартал): {len(qsummary["cells"])}')

# ------------------------------------------------------------- HTML-отчёт
CSS = """
    body{font:15px/1.5 system-ui,'Segoe UI',Arial,sans-serif;margin:0;background:#f5f3ee;color:#222}
    header{padding:26px 34px;background:#24343d;color:#eaf1f4}
    header h1{margin:0 0 6px;font-size:26px}
    header p{margin:2px 0;color:#b8c8cf}
    .wrap{padding:22px 34px;max-width:1120px}
    .toc{background:#fff;border:1px solid #d8d4c8;border-radius:8px;padding:14px 20px;margin-bottom:22px}
    .toc b{display:block;margin-bottom:4px}
    .toc a{display:inline-block;margin:2px 12px 2px 0;color:#245}
    section{margin-bottom:34px}
    h2{background:#dfe7df;padding:8px 14px;border-radius:6px;font-size:16px;border-left:5px solid #40566b;word-break:break-all}
    h3{font-size:15px;margin:16px 0 4px;color:#234;border-bottom:1px solid #e4dfd2;padding-bottom:4px}
    .cnt{font-weight:normal;color:#567;font-size:14px}
    .card{background:#fff;border:1px solid #ddd8cb;border-radius:8px;padding:12px 16px;margin:10px 0}
    .meta{color:#555;font-size:13px;margin-bottom:8px}
    .issue{font-weight:700;color:#234}
    .weight{color:#7a4;} .weight b{color:#97c}
    .entry2{color:#674}
    .author{color:#a64a14;font-weight:600}
    .quote{background:#faf7ef;border-left:3px solid #cbba9a;padding:10px 12px;font-family:Georgia,'Times New Roman',serif;font-size:15px;line-height:1.4}
    .quote mark{background:#ffe066;padding:0 1px;font-weight:600}
    .pg{color:#8a8578;font-size:11px;font-family:system-ui,Segoe UI,Arial,sans-serif}
    .empty{color:#988;font-style:italic}
    .patt{font-weight:700;color:#40566b;margin:0 0 6px}
    .brief .rule{font-family:ui-monospace,Consolas,monospace;font-size:12px;color:#6a7680;word-break:break-all}
    .brief .src{margin-top:4px}
    .brief .src a{color:#245;font-weight:600}
    .brief .quote{margin:0 0 8px}
    footer{margin:26px 34px;color:#8a8578;font-size:12px}
    """


def render_html(entries, hit_groups, meta):
    total = sum(len(v) for v in hit_groups.values())
    b = [f'<header><h1>ФантХабар — поиск по фразам</h1>'
         f'<p>Файлов: {meta["files"]} · паттернов: {len(entries)} · совпадений: {total}</p>'
         f'<p>Источники: {esc(", ".join(meta["issues"]))}</p></header>']
    b.append('<div class="wrap"><div class="toc"><b>Содержание:</b>')
    for i, e in enumerate(entries):
        b.append(f'<a href="#ph{i}">{esc(e["pattern"])} (w:{e["weight"]}, {len(hit_groups[i])})</a>')
    b.append('</div>')

    for i, e in enumerate(entries):
        hs = hit_groups[i]
        b.append(f'<section id="ph{i}"><h2>{esc(e["pattern"])} '
                 f'<span class="cnt">— вес {e["weight"]} · {len(hs)} совпад.</span></h2>')
        if not hs:
            b.append('<p class="empty">не найдено ни одного совпадения</p></section>')
            continue
        for h in hs:
            cards = []
            for pc in h['pieces']:
                core = pc['text']
                g0, g1 = pc['g0'], pc['g1']
                lo = max(0, max(h['ms'], g0) - g0)
                hi = max(0, min(h['me'], g1) - g0)
                if hi > lo:
                    out = esc(core[:lo]) + '<mark>' + esc(core[lo:hi]) + '</mark>' + esc(core[hi:])
                else:
                    out = esc(core)
                lab = f'<span class="pg">стр. {pc["page"]}, {"лев." if pc["col"]=="L" else "прав."} кол.</span> '
                cards.append(lab + out)
            meta_line = (f'<span class="issue">{esc(h["issue_file"])}</span> · '
                         f'<i>{esc(h["issue_label"])}</i> · стр. {h["first_page"]} · '
                         f'окно {esc(h["window"])} · <span class="weight">вес <b>{h["weight"]}</b></span>')
            if h['section']:
                meta_line += f' · раздел «{esc(h["section"])}»'
            if h.get('pattern') and h['pattern'] != e['pattern']:
                meta_line += f' · <span class="entry2">«{esc(h["pattern"])}»</span>'
            if h['entry']:
                meta_line += f' · <span class="entry2">запись «{esc(h["entry"])}»</span>'
            if h['author']:
                meta_line += f' · <span class="author">автор: {esc(h["author"])}</span>'
            b.append(f'<article class="card"><div class="meta">{meta_line}</div>'
                     f'<div class="quote">{" ".join(cards)}</div></article>')
        b.append('</section>')

    b.append('</div>')
    b.append('<footer>Отчёт сформирован scan_fx.py. Авторы и разделы определены эвристически '
             '(жирная строка в конце записи, прижатая к правому краю колонки); возможны пропуски. '
             'Сводка по автору×полугодию — в .summary.json и .summary.csv.</footer>')
    return ('<!DOCTYPE html><html lang="ru"><head><meta charset="utf-8">'
            '<title>ФантХабар — поиск фраз</title><style>' + CSS + '</style></head>'
            '<body>' + ''.join(b) + '</body></html>')


def _dedup_full(hits):
    """Как dedup_hits, но сохраняет исходные словари совпадений (для отчёта по авторам)."""
    hs = sorted(hits, key=lambda h: (h['ms'], h['me']))
    out = []
    for h in hs:
        if out and h['ms'] < out[-1][1]:
            if h['weight'] > out[-1][0]['weight']:
                out[-1][0] = h
            if h['me'] > out[-1][1]:
                out[-1][1] = h['me']
        else:
            out.append([h, h['me']])
    return [r for r, _ in out]


def _bin_dedup(hits, issues):
    """Привязывает совпадения к записям и дедуплицирует внутри записи.

    Возвращает список пар (автор_записи, словарь_совпадения).
    """
    finfo = {inv['file']: inv for inv in issues}
    hits_by_file = {}
    for h in hits:
        hits_by_file.setdefault(h['issue_file'], []).append(h)
    for fn in hits_by_file:
        hits_by_file[fn].sort(key=lambda h: h['ms'])
    out = []
    for fn, inv in finfo.items():
        hs = hits_by_file.get(fn, [])
        starts = [h['ms'] for h in hs]
        for e in inv['entries']:
            author = (e['author'] or '').strip() or '(без автора)'
            i = bisect.bisect_left(starts, e['start'])
            j = bisect.bisect_left(starts, e['end'])
            for h in _dedup_full(hs[i:j]):
                out.append((author, h))
    return out


def _strength(recs):
    return sum(SUPER_LOGIT if h.get('super') else logit_w(h['weight']) for h in recs)


def _match_snippet(h):
    """Точный совпавший текст (без окружающего контекста), склеенный по кускам."""
    parts = []
    for pc in h['pieces']:
        core = pc['text']
        g0, g1 = pc['g0'], pc['g1']
        lo = max(0, max(h['ms'], g0) - g0)
        hi = max(0, min(h['me'], g1) - g0)
        if hi > lo:
            frag = re.sub(r'\s+', ' ', core[lo:hi]).strip()
            if frag:
                parts.append(frag)
    return ' '.join(parts)


def _hit_card(h):
    """Карточка одного совпадения: фраза/паттерн + вес + цитата с подсветкой."""
    cards = []
    for pc in h['pieces']:
        core = pc['text']
        g0, g1 = pc['g0'], pc['g1']
        lo = max(0, max(h['ms'], g0) - g0)
        hi = max(0, min(h['me'], g1) - g0)
        if hi > lo:
            out = esc(core[:lo]) + '<mark>' + esc(core[lo:hi]) + '</mark>' + esc(core[hi:])
        else:
            out = esc(core)
        lab = f'<span class="pg">стр. {pc["page"]}, {"лев." if pc["col"]=="L" else "прав."} кол.</span> '
        cards.append(lab + out)
    title = ('⭐ ' if h.get('super') else '') + esc(h['pattern'])
    meta_line = (f'<span class="weight">вес <b>{h["weight"]}</b></span> · '
                 f'<span class="issue">{esc(h["issue_file"])}</span> · '
                 f'<i>{esc(h["issue_label"])}</i> · стр. {h["first_page"]}')
    if h['section']:
        meta_line += f' · раздел «{esc(h["section"])}»'
    if h['entry']:
        meta_line += f' · <span class="entry2">запись «{esc(h["entry"])}»</span>'
    return (f'<article class="card"><div class="patt">{title}</div>'
            f'<div class="meta">{meta_line}</div>'
            f'<div class="quote">{" ".join(cards)}</div></article>')


def render_authors(hits, issues):
    """Отчёт по авторам: у каждого автора — фразы и цитаты, по убыванию веса.

    Без разбивки на временные окна. Автор берётся как автор записи (как в скоринге),
    перекрывающиеся синонимичные совпадения дедуплицируются.
    """
    by_author = {}
    for author, h in _bin_dedup(hits, issues):
        by_author.setdefault(author, []).append(h)

    if not by_author:
        return ('<!DOCTYPE html><html lang="ru"><head><meta charset="utf-8">'
                '<title>ФантХабар — отчёт по авторам</title><style>' + CSS + '</style></head>'
                '<body><p class="empty">Совпадений нет.</p></body></html>')

    strength = {a: _strength(recs) for a, recs in by_author.items()}
    order = sorted(by_author.keys(), key=lambda a: (-strength[a], a))

    total = sum(len(v) for v in by_author.values())
    b = [f'<header><h1>ФантХабар — отчёт по авторам</h1>'
         f'<p>Авторов: {len(order)} · фраз (после дедупликации): {total}</p>'
         f'<p>Источники: {esc(", ".join(sorted({h["issue_file"] for h in hits})))}</p></header>']
    b.append('<div class="wrap"><div class="toc"><b>Авторы (по убыванию силы сигнала):</b>')
    for k, a in enumerate(order):
        b.append(f'<a href="#au{k}">{esc(a)} ({len(by_author[a])})</a>')
    b.append('</div>')

    for k, author in enumerate(order):
        recs = sorted(by_author[author],
                      key=lambda h: (-h['weight'], h['issue_file'], h.get('first_page') or 0))
        b.append(f'<section id="au{k}"><h2>{esc(author)} '
                 f'<span class="cnt">— сила {strength[author]:.2f} · фраз {len(recs)} · '
                 f'уник. {len({h["pattern"] for h in recs})}</span></h2>')
        for h in recs:
            b.append(_hit_card(h))
        b.append('</section>')

    b.append('</div>')
    b.append('<footer>Отчёт по авторам сформирован scan_fx.py: фразы внутри автора '
             'отсортированы по убыванию веса, без разбивки на временные окна. '
             'Перекрывающиеся синонимичные совпадения дедуплицированы (как в скоринге).</footer>')
    return ('<!DOCTYPE html><html lang="ru"><head><meta charset="utf-8">'
            '<title>ФантХабар — отчёт по авторам</title><style>' + CSS + '</style></head>'
            '<body>' + ''.join(b) + '</body></html>')


def render_quarters(hits, issues):
    """Отчёт, аналогичный авторскому, но с группировкой по кварталам (3 мес.).

    Внутри квартала — авторы по убыванию силы сигнала, у автора фразы по убыванию веса.
    """
    qgroups = {}
    for author, h in _bin_dedup(hits, issues):
        qlab = f'{h["year"]}-Q{(h["month"] - 1) // 3 + 1}'
        qgroups.setdefault(qlab, {}).setdefault(author, []).append(h)

    if not qgroups:
        return ('<!DOCTYPE html><html lang="ru"><head><meta charset="utf-8">'
                '<title>ФантХабар — отчёт по кварталам</title><style>' + CSS + '</style></head>'
                '<body><p class="empty">Совпадений нет.</p></body></html>')

    qorder = sorted(qgroups.keys())
    total = sum(len(r) for bya in qgroups.values() for r in bya.values())
    src = sorted({h['issue_file'] for h in hits})
    b = [f'<header><h1>ФантХабар — отчёт по кварталам</h1>'
         f'<p>Кварталов: {len(qorder)} · фраз (после дедупликации): {total}</p>'
         f'<p>Источники: {esc(", ".join(src))}</p></header>']
    b.append('<div class="wrap"><div class="toc"><b>Кварталы:</b>')
    for k, q in enumerate(qorder):
        nphr = sum(len(r) for r in qgroups[q].values())
        b.append(f'<a href="#q{k}">{esc(q)} ({len(qgroups[q])} авт., {nphr} фраз)</a>')
    b.append('</div>')

    for k, q in enumerate(qorder):
        bya = qgroups[q]
        strength = {a: _strength(recs) for a, recs in bya.items()}
        order = sorted(bya.keys(), key=lambda a: (-strength[a], a))
        nphr = sum(len(r) for r in bya.values())
        b.append(f'<section id="q{k}"><h2>{esc(q)} '
                 f'<span class="cnt">— авторов {len(bya)} · фраз {nphr}</span></h2>')
        for author in order:
            recs = sorted(bya[author],
                          key=lambda h: (-h['weight'], h['issue_file'], h.get('first_page') or 0))
            b.append(f'<h3>{esc(author)} '
                     f'<span class="cnt">— сила {strength[author]:.2f} · фраз {len(recs)}</span></h3>')
            for h in recs:
                b.append(_hit_card(h))
        b.append('</section>')

    b.append('</div>')
    b.append('<footer>Отчёт по кварталам сформирован scan_fx.py: внутри квартала — авторы '
             'по убыванию силы сигнала, фразы автора — по убыванию веса. '
             'Перекрывающиеся синонимичные совпадения дедуплицированы (как в скоринге).</footer>')
    return ('<!DOCTYPE html><html lang="ru"><head><meta charset="utf-8">'
            '<title>ФантХабар — отчёт по кварталам</title><style>' + CSS + '</style></head>'
            '<body>' + ''.join(b) + '</body></html>')


def render_authors_brief(hits, issues):
    """Краткий текстовый отчёт по авторам: вхождение + заматченный текст.

    Формат строки вхождения: [вес] правило — источник (выпуск, стр., колонка) :: «текст».
    Авторы — по убыванию силы сигнала, внутри автора — по убыванию веса.
    """
    by_author = {}
    for author, h in _bin_dedup(hits, issues):
        by_author.setdefault(author, []).append(h)

    if not by_author:
        return 'ФантХабар — краткий отчёт по авторам\n\nСовпадений нет.\n'

    strength = {a: _strength(recs) for a, recs in by_author.items()}
    order = sorted(by_author.keys(), key=lambda a: (-strength[a], a))
    total = sum(len(v) for v in by_author.values())

    lines = ['ФантХабар — краткий отчёт по авторам',
             f'Авторов: {len(order)} · вхождений (после дедупликации): {total}',
             'Формат: [вес] правило — источник (выпуск, стр., колонка) :: «заматченный текст»',
             '']
    for author in order:
        recs = sorted(by_author[author],
                      key=lambda h: (-h['weight'], h['issue_file'], h.get('first_page') or 0))
        lines.append(f'{author} — сила {strength[author]:.2f} · вхождений: {len(recs)}')
        for h in recs:
            star = '⭐ ' if h.get('super') else ''
            src = h['issue_file']
            if h.get('first_page'):
                src += f", стр. {h['first_page']}"
            pc = h['pieces'][0] if h['pieces'] else {}
            if pc.get('col'):
                src += f", {'лев.' if pc['col'] == 'L' else 'прав.'} кол."
            sn = _match_snippet(h)
            entry = f"  [{h['weight']}] {star}{h['pattern']} — {src}"
            if sn:
                entry += f" :: «{sn}»"
            lines.append(entry)
        lines.append('')
    return '\n'.join(lines)


def render_authors_brief_html(hits, issues, pdf_dir, out_html):
    """Краткий HTML-вариант отчёта по авторам: вхождение + текст + ссылка на PDF.

    Ссылка на выпуск строится относительно HTML-файла, чтобы её можно было открыть
    прямо из папки (локально), с якорем #page для перехода на страницу.
    """
    by_author = {}
    for author, h in _bin_dedup(hits, issues):
        by_author.setdefault(author, []).append(h)

    if not by_author:
        return ('<!DOCTYPE html><html lang="ru"><head><meta charset="utf-8">'
                '<title>ФантХабар — кратко по авторам</title><style>' + CSS + '</style></head>'
                '<body><p class="empty">Совпадений нет.</p></body></html>')

    strength = {a: _strength(recs) for a, recs in by_author.items()}
    order = sorted(by_author.keys(), key=lambda a: (-strength[a], a))
    total = sum(len(v) for v in by_author.values())

    out_dir = os.path.dirname(os.path.abspath(out_html))

    def pdf_link(h):
        fn = h['issue_file']
        abs_pdf = os.path.abspath(os.path.join(pdf_dir, fn))
        href = os.path.relpath(abs_pdf, out_dir).replace(os.sep, '/')
        page = h.get('first_page')
        if page:
            href += f'#page={page}'
        pc = h['pieces'][0] if h['pieces'] else {}
        label = fn + (f', стр. {page}' if page else '')
        if pc.get('col'):
            label += f", {'лев.' if pc['col'] == 'L' else 'прав.'} кол."
        return f'<a href="{esc(href)}">{esc(label)}</a>'

    b = [f'<header><h1>ФантХабар — кратко по авторам</h1>'
         f'<p>Авторов: {len(order)} · вхождений (после дедупликации): {total}</p>'
         f'<p>У каждого вхождения — вес, правило, заматченный текст и ссылка на выпуск (PDF).</p></header>']
    b.append('<div class="wrap"><div class="toc"><b>Авторы (по убыванию силы сигнала):</b>')
    for k, a in enumerate(order):
        b.append(f'<a href="#au{k}">{esc(a)} ({len(by_author[a])})</a>')
    b.append('</div>')

    for k, author in enumerate(order):
        recs = sorted(by_author[author],
                      key=lambda h: (-h['weight'], h['issue_file'], h.get('first_page') or 0))
        b.append(f'<section id="au{k}"><h2>{esc(author)} '
                 f'<span class="cnt">— сила {strength[author]:.2f} · вхождений {len(recs)}</span></h2>')
        for h in recs:
            star = '⭐ ' if h.get('super') else ''
            sn = _match_snippet(h)
            quote = f'<div class="quote">«{esc(sn)}»</div>' if sn else ''
            b.append(f'<article class="card brief">'
                     f'{quote}'
                     f'<div class="meta">'
                     f'<div><span class="weight">вес <b>{h["weight"]}</b></span> · '
                     f'<span class="rule">{star}{esc(h["pattern"])}</span></div>'
                     f'<div class="src">{pdf_link(h)}</div>'
                     f'</div></article>')
        b.append('</section>')

    b.append('</div>')
    b.append('<footer>Краткий отчёт по авторам сформирован scan_fx.py. Якорь #page в ссылке '
             'работает не во всех встроенных просмотрщиках PDF — ориентируйтесь по номеру '
             'страницы и колонке.</footer>')
    return ('<!DOCTYPE html><html lang="ru"><head><meta charset="utf-8">'
            '<title>ФантХабар — кратко по авторам</title><style>' + CSS + '</style></head>'
            '<body>' + ''.join(b) + '</body></html>')


if __name__ == '__main__':
    main()
