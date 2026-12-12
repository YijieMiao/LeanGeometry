"""Build an offline dependency browser from the public ledgers, without a PDF copy."""
import csv
import graphlib
import json
from pathlib import Path

here = Path(__file__).resolve().parent
root = here.parent / 'docs'


def rows(name):
    with (root / name).open(encoding='utf8') as f:
        yield from csv.DictReader(f, delimiter='\t')


def deps(row):
    return [d.strip() for d in row['prerequisites'].split(',') if d.strip() not in ('', '—')]


items = {}
codes = dict(zip(['原结论已证', '定义已实现', '反例及订正已证', '部分完成', '尚未完成'], 'VDCPN'))
for r in rows('progress.tsv'):
    entry = {k: r[k] for k in ('kind', 'page', 'statement', 'evidence', 'status', 'result')}
    links = []
    names, hrefs = r['declarations'].split(), r['sourceLinks'].split()
    if len(names) != len(hrefs):
        raise ValueError(r['ID'])
    for decl, href in zip(names, hrefs):
        if decl == '—':
            continue
        file, line = href.split('#L')
        text = (root / file).read_text().splitlines()[int(line)-1]
        if decl.split('.')[-1] not in text:
            raise ValueError((decl, href, text))
        links.append(dict(decl=decl, href=href))
    entry.update(dependencies=deps(r), code=codes[r['status']], tex=r['texLines'], links=links)
    items[r['ID']] = entry
for r in rows('equations.tsv'):
    items[r['ID']] = dict(kind='Equation', page=r['page'], label=r['label'], dependencies=deps(r))
for r in rows('references.tsv'):
    items[r['ID']] = dict(kind='External', page=r['page'], citation='讲义文献 [' +
                          r['ID'][1:] + '] · ' + r['bibkey'], dependencies=[])

graph = {k: v['dependencies'] for k, v in items.items()}
order = list(graphlib.TopologicalSorter(graph).static_order())
if set(order) != set(items):
    raise ValueError('Unknown prerequisites: ' + str(set(order) - set(items)))
db = json.dumps(dict(items=items, order=list(items)), ensure_ascii=False, separators=(',', ':'))
template = (here / 'explorer.html.in').read_text()
(root / 'Dependencies.html').write_text(template.replace('/*CATALOG*/', db.replace('<', r'\u003c')))
print(len(items), 'nodes,', sum(map(len, graph.values())), 'edges,',
      sum(len(x.get('links', [])) for x in items.values()), 'checked Lean links')
