#!/usr/bin/env python3
"""Показать записи (entries) вокруг заголовков-авторов, чтобы понять атрибуцию."""
import os, sys
import scan_fx as S

fn = sys.argv[1] if len(sys.argv) > 1 else 'fx025.pdf'
needle = sys.argv[2] if len(sys.argv) > 2 else 'ИЗБА'
inv = S.analyze_pdf(os.path.join('phantabar', fn))
sg = inv['search']
print(f'{fn}: section={inv["section"]}')
for i, e in enumerate(inv['entries']):
    a = (e['author'] or '').strip() or '(без автора)'
    text = ' '.join(sg[e['start']:e['end']].split())
    if needle.upper() in text.upper():
        print(f'  [{i:3d}] len={e["len"]:5d} header={e["header"]!r} author={a!r}')
        print(f'        {text[:110]!r}')