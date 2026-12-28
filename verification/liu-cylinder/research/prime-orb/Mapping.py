"""Reproduce the resident-bounded price_pair map. Python 3.11+, standard library."""
from collections import defaultdict, deque
from hashlib import sha256
from pathlib import Path
import gzip
import argparse
import csv
import io

HERE = Path(__file__).resolve().parent
PREFIX = 'OAI.NumberTheory.Transcendence.Tensor.'
ROOT = 'OrbArithmetic.price_pair'
MATRIX = 'FieldTarget.OrbMatrixInput.matrix_obstruction'
LOCAL = 'FieldTarget.OrbPriceInput.local_product'


def read(folder):
    graph = (folder / 'graph.tsv.gz').read_bytes()
    resident = (folder / 'resident.txt').read_bytes()
    if sha256(graph).hexdigest() != '12e8ace9ec323a7af1bd851e417463bcac4ff9f49bb7271a685b81f2a6377241':
        raise ValueError('Unexpected graph')
    if sha256(resident).hexdigest() != 'dfa141a49e8cee3e56143bf6fd55770bc6f376bc6f02fab1e59b5ec4ff68d53f':
        raise ValueError('Unexpected residents')
    rows = [s.split('\t') for s in gzip.decompress(graph).decode('utf-8-sig').splitlines()]
    ids = {r[1]: i for i, r in enumerate(rows)}
    stop = {ids[n] for n in resident.decode('utf-8-sig').splitlines()}
    if len(stop) != 29 or len(ids) != len(rows):
        raise ValueError('Unexpected names')
    return rows, ids, stop


def walk(start, edges, stop):
    parents = {start: None}
    queue = deque([start])
    while queue:
        i = queue.popleft()
        for j in sorted(edges[i] - stop):
            if j not in parents:
                parents[j] = i
                queue.append(j)
    return parents


def indices(s):
    return {int(k) for k in s.split(',') if k}


def group(m):
    if not m.startswith(PREFIX):
        return 'context'
    name = m.removeprefix(PREFIX)
    if name.startswith('Diagonal.'):
        short = name.partition('.')[2]
        for key in ('DSL', 'Disk', 'Grammar', 'Host', 'Patch', 'PhaseA', 'PhaseB', 'Separator', 'Soup'):
            if short.startswith(key):
                return key
        return 'Diagonal support'
    return name.split('.')[0]


def render(folder):
    rows, ids, stop = read(folder)
    edges = [indices(r[4]) for r in rows]
    types = [indices(r[5]) for r in rows]
    parent, matrix, local = [walk(ids[k], edges, stop) for k in (ROOT, MATRIX, LOCAL)]
    tensor = {i for i in parent if rows[i][0].startswith(PREFIX)}
    a, b = tensor.intersection(matrix), tensor.intersection(local)
    owners = defaultdict(list)
    users = defaultdict(set)
    for i in parent:
        if i in tensor:
            owners[rows[i][0]].append(i)
        if not types[i] <= edges[i] or rows[i][3] != 'false':
            raise ValueError(rows[i][1])
        for j in edges[i] - stop:
            users[j].add(i)
    if (len(parent), len(tensor), len(owners), len(a), len(b), len(a & b), a | b) != (
            8455, 5250, 94, 4460, 822, 32, tensor):
        raise ValueError('Unexpected closure')
    lines = ['id\tname\towner\tgroup\tkind\tbranch\tparent\ttype\tadditional\tusers']
    join = lambda s: ','.join(map(str, sorted(s)))
    theorem = lambda i: rows[i][2] == 'true'
    for i in sorted(parent, key=lambda j: (group(rows[j][0]), rows[j][0], rows[j][1])):
        m, n = rows[i][:2]
        branch = ('both' if i in local else 'matrix') if i in matrix else (
            'local' if i in local else 'other')
        lines.append('\t'.join([str(i), n, m, group(m), 'theorem' if theorem(i) else 'other',
                                branch, '' if parent[i] is None else str(parent[i]),
                                join(types[i] - stop), join(edges[i] - types[i] - stop), join(users[i])]))
    table = ['| Group | Module | Names | Theorems | M only | Both | L only |',
             '|---|---|---:|---:|---:|---:|---:|']
    for m in sorted(owners, key=lambda m: (group(m), m)):
        s = set(owners[m])
        table.append(f'| {group(m)} | `{m.removeprefix(PREFIX)}` | {len(s)} | {sum(map(theorem,s))} | '
                     f'{len(s-b)} | {len(s&a&b)} | {len(s-a)} |')
    table.append(f'| **Total** | **{len(owners)} modules** | {len(tensor)} | {sum(map(theorem,tensor))} | '
                 f'{len(a-b)} | {len(a&b)} | {len(b-a)} |')
    return '\n'.join(lines) + '\n', '\n'.join(table) + '\n'


def trace(tsv, name):
    entries = {r['id']: r for r in csv.DictReader(io.StringIO(tsv), delimiter='\t')}
    item = next((r for r in entries.values() if r['name'] == name), None)
    if not item:
        raise SystemExit('No such name in this bounded walk')
    path = []
    while item:
        previous = entries.get(item['parent'])
        kind = 'root' if not previous else (
            'type' if item['id'] in previous['type'].split(',') else 'additional')
        path.append(f"{kind:10} {item['id']:>6}  {item['name']}  [{item['owner']}]")
        item = previous
    print(*reversed(path), sep='\n')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--folder', type=Path, default=HERE / 'orb-reinforce28/clients-Final')
    parser.add_argument('--write', action='store_true', help='refresh TSV and final Markdown table')
    parser.add_argument('--trace', help='show one shortest path to an exact declaration name')
    args = parser.parse_args()
    tsv, table = render(args.folder)
    md = HERE / 'Mapping.md'
    marker = '<!-- module table -->\n'
    head, found, old = md.read_text(encoding='utf-8').partition(marker)
    if not found:
        raise ValueError('Missing module table marker')
    for p, content in [(HERE / 'Mapping.tsv', tsv), (md, head + marker + table)]:
        if args.write:
            p.write_text(content, encoding='utf-8', newline='\n')
        elif p.read_text(encoding='utf-8') != content:
            raise ValueError(f'Stale {p.name}')
    print('Matched 8,455 project names, 5,250 Tensor names and 94 owners.')
    if args.trace:
        trace(tsv, args.trace)
