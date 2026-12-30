"""Build or byte-check the offline reader from the published proof map and ranking."""
import argparse
from collections import Counter
import csv
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent
PREFIX = 'OAI.NumberTheory.Transcendence.Tensor.'
TIERS = ['Epic', 'Novel', 'Chapter', 'Poem']
MEASURES = ('rank score depth support tensor_support downstream tensor_downstream users user_owners '
            'cross_users cross_owners importers scale_pct impact_pct magnitude_pct cut tensor_cut '
            'downstream_pct cut_pct original_rank original_score cut_rank').split()


def check(ok, message):
    if not ok:
        raise ValueError(message)


def table(name):
    with (HERE / (name + '.tsv')).open(encoding='utf8', newline='') as f:
        return list(csv.DictReader(f, delimiter='\t'))


def ids(s):
    return [int(i) for i in s.split(',') if i]


def payload():
    graph, ranking, owners, guides = map(table, ['Mapping', 'Ranking', 'RankOwners', 'MappingGuide'])
    nodes = {int(r['id']): r for r in graph}
    names = {r['name']: i for i, r in nodes.items()}
    check(len(nodes) == len(names) == len(graph) == 8455, 'Unexpected graph')
    root = names['OrbArithmetic.price_pair']
    modules = sorted({r['owner'] for r in graph})
    mid = {name: i for i, name in enumerate(modules)}
    ranks = {int(r['id']): r for r in ranking}
    check(len(ranks) == len(ranking) == 3555 and ranks.keys() == {
        i for i, r in nodes.items() if r['kind'] == 'theorem' and r['owner'].startswith(PREFIX)
    }, 'Wrong theorem selection')
    check(Counter(r['tier'] for r in ranking) == dict(zip(TIERS, [178, 533, 1067, 1777])), 'Tier totals')
    examples = {mid[r['owner']]: [names[r['example']], r['meaning'], r['proves']] for r in guides}
    check(len(examples) == len(owners) == len(guides) == 94 and
          examples.keys() == {mid[r['owner']] for r in owners}, 'Module guide mismatch')
    for r in owners:
        m = mid[r['owner']]
        check(nodes[examples[m][0]]['owner'] == r['owner'], 'Example owner mismatch')
        imported = [mid[n] for n in r['importer_names'].split(',') if n]
        check(len(imported) == int(r['importers']), 'Importer count mismatch')
        examples[m].append(imported)
    # Store the common part of successive sorted names once. Prefix lengths count JS UTF-16 units.
    entries, stats, previous = [], {}, ''
    reverse = {i: set() for i in nodes}
    for name in sorted(names):
        i = names[name]
        r = nodes[i]
        common = 0
        for a, b in zip(previous, name):
            if a != b:
                break
            common += 1
        length = len(name[:common].encode('utf-16-le')) // 2
        previous = name
        typ, extra = ids(r['type']), ids(r['additional'])
        for j in typ + extra:
            reverse[j].add(i)
        parent = int(r['parent']) if r['parent'] else None
        check((parent is None and i == root) or parent in ids(r['users']), 'Bad parent')
        entries.append([i, length, name[common:], mid[r['owner']], r['group'], r['kind'] == 'theorem',
                        r['branch'], parent, typ, extra])
        if i in ranks:
            t = ranks[i]
            check(all(t[k] == r[k] for k in ('name', 'owner', 'group', 'branch', 'parent'))
                  and int(t['users']) == len(ids(r['users']))
                  and int(t['importers']) == len(examples[mid[r['owner']]][3]), 'Bad ranking join')
            stats[i] = [t['tier'], t['original_tier']] + [
                float(t[k]) if '.' in t[k] else int(t[k]) for k in MEASURES]
    check(all(reverse[i] == set(ids(r['users'])) for i, r in nodes.items()), 'Bad reverse links')
    for i in nodes:
        j, visited = i, set()
        while j != root:
            check(j not in visited, 'Cyclic route')
            visited.add(j)
            j = int(nodes[j]['parent'])
        if i in ranks:
            check(int(ranks[i]['depth']) == len(visited), 'Bad depth')
    return dict(root=root, prefix=PREFIX, modules=modules, entries=entries, stats=stats,
                examples=examples, measures=['tier', 'original_tier'] + MEASURES, tiers=TIERS)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--write', action='store_true', help='regenerate Explorer.html')
    args = parser.parse_args()
    template = (HERE / 'Explorer.template.html').read_text(encoding='utf8')
    check(template.count('@@DATA@@') == 1, 'Missing or repeated data marker')
    data = json.dumps(payload(), ensure_ascii=False, separators=(',', ':'), allow_nan=False)
    result = template.replace('@@DATA@@', data.replace('<', r'\u003c')).encode('utf8')
    output = HERE / 'Explorer.html'
    if args.write:
        output.write_bytes(result)
    check(output.read_bytes() == result, 'Stale HTML. Run python -B Explorer.py --write')
    print('Explorer verified. 8,455 names, 3,555 ranked theorems, 94 guides.', len(result), 'bytes.')


if __name__ == '__main__':
    main()
