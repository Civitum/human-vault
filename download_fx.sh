#!/usr/bin/env bash
# Одноразовый инструмент: скачивает все выпуски "Фантхабара" с https://bvi.rusf.ru/fx/
# Схема имён: fx001.pdf ... fx035.pdf. Складывает в папку (по умолчанию ./phantabar).
# Позволяет перезапускать: уже скачанные файлы пропускаются.

set -euo pipefail

BASE_URL="http://bvi.rusf.ru/fx"   # сервер отдаёт и по https, но http надёжнее для Apache/1.3
DEST="${1:-phantabar}"
FIRST="${2:-1}"      # можно указать диапазон вручную
LAST="${3:-35}"

mkdir -p "$DEST"

# Определяем фактический список выпусков из листинга каталога;
# если листинг недоступен — берём захардкоженный диапазон.
nums=$(curl -fsSL --retry 3 "$BASE_URL/" 2>/dev/null | grep -oE 'href="fx[0-9]+\.pdf"' | grep -oE '[0-9]+' | sort -u) || true
if [ -z "$nums" ]; then
    echo "Предупреждение: не удалось получить листинг каталога, использую диапазон $FIRST..$LAST" >&2
    nums=$(seq -w "$FIRST" "$LAST")
fi

count=0
skipped=0
for n in $nums; do
    # 10#$n — чтобы числа вроде 008/009 не трактовались как восьмеричные
    file="fx$(printf '%03d' "$((10#$n))").pdf"
    dest="$DEST/$file"

    if [ -s "$dest" ]; then
        echo "Пропуск: $file уже скачан"
        skipped=$((skipped + 1))
        continue
    fi

    echo "Скачиваю $file ..."
    if ! curl -fsSL --retry 3 --retry-delay 2 --connect-timeout 30 -o "$dest" "$BASE_URL/$file"; then
        echo "Ошибка при скачивании $file" >&2
        rm -f "$dest"
        exit 1
    fi

    # Проверяем, что это действительно PDF
    if ! head -c 5 "$dest" 2>/dev/null | grep -q '%PDF'; then
        echo "Ошибка: $file не похож на PDF" >&2
        rm -f "$dest"
        exit 1
    fi

    count=$((count + 1))
done

echo "Готово: скачано $count, пропущено $skipped. Файлы в папке: $DEST"