"""Look up the checked chain to any OpenAI module in the selected proof.

A witness is one path, not a claim that a different proof needs the module.
The published index records shared prefixes only once.
"""
import argparse
from collections import Counter, deque
from array import array
import json
from pathlib import Path
import sys
sys.dont_write_bytecode = True

from audit import ALLOWED, E, TARGET, digest_pairs, imported, read, upstream


PARTS = {'route': 'FieldTarget.PrimePairs.AxisRoute.conclusion',
         'signal': 'FieldTarget.AxisSignal.signal',
         'control': 'FieldTarget.AxisControl.control',
         'price': 'FieldTarget.AxisPrice.at_embedding'}


def partitions(names, modules, edges):
    """Full kernel closures of the four arguments and whatever bypasses them."""
    roots = {k: names.index(n) for k, n in PARTS.items()}
    def reachable(start, stop=()):
        todo = [start]
        seen = set(stop)
        result = set()
        while todo:
            i = todo.pop()
            if i not in seen:
                seen.add(i)
                result.add(modules[i])
                todo.extend(edges[i])
        return upstream(result)
    groups = {k: reachable(i) for k, i in roots.items()}
    groups['outside'] = reachable(0, roots.values())
    return {m: sorted(k for k, group in groups.items() if m in group) for m in sorted(upstream(modules))}


def build(path, selected=True):
    names, modules, kinds, values, links = [], [], [], [], []
    parent = {0: -1}
    with path.open(encoding='utf8') as stream:
        assert sorted(json.loads(next(stream))) == ALLOWED
        loaded = set(json.loads(next(stream)))
        assert upstream(loaded) == upstream(imported(selected))
        for i, line in enumerate(stream):
            n, m, kind, edges, body = json.loads(line)
            assert i in parent and m in loaded and set(body) <= set(edges)
            names.append(n)
            modules.append(m)
            kinds.append(kind)
            values.append(body)
            links.append(array("I", edges))
            for j in edges:
                parent.setdefault(j, i)
    assert len(parent) == len(names) and names[0] == TARGET
    # Prefer a chain of theorem values. Prefer a terminal theorem to a
    # definition. Otherwise take a shortest path in the full kernel graph.
    value_parent = {0: -1}
    q = deque([0])
    while q:
        i = q.popleft()
        for j in values[i]:
            if j not in value_parent:
                value_parent[j] = i
                q.append(j)
    rep = {}
    for i in list(value_parent) + list(range(len(names))):
        m = modules[i]
        if not m.startswith('OAI.'):
            continue
        priority = 0 if i not in value_parent else (2 if kinds[i] == 'theorem' else 1)
        if m not in rep or priority > rep[m][0]:
            rep[m] = (priority, i)
    nodes, refs, keys = [], {}, {}

    def add(i, pv):
        if i == -1:
            return -1
        j = pv[i]
        preceding = add(j, pv)
        label = 'root' if j == -1 else ('value' if i in values[j] else 'kernel')
        key = (preceding, label, names[i], modules[i])
        if key not in refs:
            refs[key] = len(nodes)
            nodes.append(list(key))
        return refs[key]

    for m, (priority, i) in sorted(rep.items()):
        idx = add(i, value_parent if priority else parent)
        keys[m] = [['kernel', 'value', 'theorem'][priority], idx]
    parts = partitions(names, modules, links)
    return {'target': TARGET, 'closureDigest': digest_pairs(zip(names, modules)), 'parts': parts,
            'nodes': nodes, 'modules': keys}


def chain(data, name):
    pos = data['modules'][name][1]
    result = []
    while pos != -1:
        row = data['nodes'][pos]
        assert -1 <= row[0] < pos
        result.append(row)
        pos = row[0]
    return result[::-1]


def verify(data, report):
    assert data['target'] == TARGET and data['closureDigest'] == report['closureDigest']
    assert set(data['modules']) == set(report['upstreamProof'])
    assert set(data['parts']) == set(data['modules'])
    for keys in data['parts'].values():
        assert keys and set(keys) <= set(PARTS) | {'outside'}
    assert data['nodes'][0] == [-1, 'root', TARGET, 'AxisCylinder']
    for m, (kind, _) in data['modules'].items():
        steps = chain(data, m)
        assert steps[0] == data['nodes'][0] and steps[-1][-1] == m
        assert all(x[1] in ('kernel', 'value') for x in steps[1:])
        assert kind in ('kernel', 'theorem', 'value')
        assert (kind == 'kernel') == any(x[1] == 'kernel' for x in steps)
    print('AXIS_MODULE_PATHS', len(data['modules']), dict(Counter(k for k, _ in data['modules'].values())))


def main():
    if not __debug__:
        raise RuntimeError('Enable assertions')
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--graph', type=Path, help='reconstruct the index from selected graph.ndjson')
    p.add_argument('--record', action='store_true', help='save the reconstructed index')
    p.add_argument('--path', help='module name or unambiguous suffix')
    p.add_argument('--list', action='store_true')
    p.add_argument('--parts', action='store_true', help='count modules by the steps reaching them')
    args = p.parse_args()
    idx = E / 'atlas.json'
    report = read(E / 'selected-report.json')
    if args.record and not args.graph:
        p.error('--record requires --graph')
    if args.graph:
        data = build(args.graph)
        verify(data, report)
        if args.record:
            idx.write_text(json.dumps(data, ensure_ascii=False, indent=1, sort_keys=True) + '\n',
                           encoding='utf8', newline='\n')
    else:
        data = read(idx)
        verify(data, report)
    if args.parts:
        groups = Counter(tuple(ks) for ks in data['parts'].values())
        for labels, num in groups.most_common():
            print(num, ' + '.join(labels))
    if args.list:
        for m, (k, _) in sorted(data['modules'].items()):
            print(k, m, ",".join(data['parts'][m]))
    if args.path:
        hits = [m for m in data['modules'] if m == args.path or m.endswith('.' + args.path)]
        if len(hits) != 1:
            p.error(f'{len(hits)} matches. Use --list for complete module names.')
        print('Reached via', ', '.join(data['parts'][hits[0]]))
        for _, label, n, m in chain(data, hits[0]):
            print(f'{label:6} {n}  [{m}]')


if __name__ == '__main__':
    main()
