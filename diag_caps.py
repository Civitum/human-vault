#!/usr/bin/env python3
"""Поиск кандидатов в «заголовки-авторы»: короткие строки, не похожие на
обычный текст, не распознанные текущими правилами (HEAD/ENTR/AUTH).
Печатает строку с форматированием, чтобы выработать правила."""
import pymupdf, os, re, sys

def uppercase_ratio(t):
    letters = [ch for ch in t if ch.isalpha()]
    return sum(1 for ch in letters if ch.isupper()) / len(letters) if letters else 0.0

def page_lines(page):
    W = page.rect.width
    mid = W / 2
    cols = {'L': [], 'R': []}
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
            y = min(s['bbox'][1] for s in spans)
            sz = max(s['size'] for s in spans)
            bold = any(s['flags'] & 16 for s in spans)
            t = text.strip()
            if not t:
                continue
            if y < 62 and sz >= 14:
                continue
            if sz >= 16 and y < 70 and x0 > W - 130 and re.fullmatch(r'\d{1,3}', t):
                continue
            c = 'L' if (x0 + x1) / 2 <= mid else 'R'
            cols[c].append((y, x0, x1, sz, bold, t))
    return cols

# порог: короткая строка, КАПС/с '#', не слишком длинная
MIN_LEN = 3
MAX_LEN = 70

for fn in sorted(os.listdir('phantabar')):
    if not fn.endswith('.pdf'):
        continue
    doc = pymupdf.open(os.path.join('phantabar', fn))
    for pno in range(len(doc)):
        cols = page_lines(doc[pno])
        for c in ('L', 'R'):
            lines = cols[c]
            if not lines:
                continue
            col_left = min(r[1] for r in lines)
            col_right = max(r[2] for r in lines)
            for y, x0, x1, sz, bold, t in lines:
                if not (MIN_LEN <= len(t) <= MAX_LEN):
                    continue
                up = uppercase_ratio(t)
                has_hash = '#' in t
                # кандидат: КАПС-строка ИЛИ содержит '#'
                if not (up >= 0.6 or has_hash):
                    continue
                # пропускаем явный номер страницы/шапку
                if re.fullmatch(r'\d{1,3}', t):
                    continue
                gap = x0 - col_left
                right_gap = col_right - x1
                print(f'{fn} p{pno+1:3d} {c} y={y:4.0f} x0={x0:4.0f} x1={x1:4.0f} '
                      f'sz={sz:4.1f} {"B" if bold else " "} gap={gap:4.0f} rgap={right_gap:4.0f} '
                      f'up={up:.2f} {t!r}')