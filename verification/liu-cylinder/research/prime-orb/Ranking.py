"""Rank all mapped Tensor theorems and check the published tables. Python 3.11+."""
import argparse
import csv
from collections import Counter, defaultdict, deque
from hashlib import sha256
from io import StringIO
from pathlib import Path
import re

import sys
sys.path.insert(0, str(Path(__file__).resolve().parent))
import Mapping
import Verify

HERE = Path(__file__).resolve().parent
BASE = 'orb-reinforce28/clients-Final/'
IMPORT_HASH = '0b4df7d1d5ade482ae4efc2e11d8fbb41c973c07885e306c5a773bc883482c31'
SOURCE_HASH = '528b27205599040cd446d556cb8fb8c4c3eb9525d7cf058207b1edfec4b02e3f'
TIERS = ('Poem', 'Chapter', 'Novel', 'Epic')
FIELDS = ('rank tier score id name owner group branch parent depth support tensor_support '
          'downstream tensor_downstream users user_owners cross_users cross_owners importers '
          'scale_pct impact_pct magnitude_pct cut tensor_cut downstream_pct cut_pct '
          'original_rank original_tier original_score cut_rank').split()
OWNER_FIELDS = 'owner group theorems poems chapters novels epics importers importer_names leader_id'.split()


def check(test, message):
    if not test:
        raise ValueError(message)


def read_imports(owners, source_root):
    key = BASE + 'imports.tsv'
    raw = Verify.records({key})[key]
    check(sha256(raw).hexdigest() == IMPORT_HASH, 'Wrong import record')
    edges = {(a, b) for a, b in csv.reader(StringIO(raw.decode()), delimiter='\t')
             if a in owners and b in owners and a != b}
    check(len(edges) == 161, 'Unexpected owner imports')
    pins = (HERE / 'orb-arithmetic27/rate/upstream.tsv').read_bytes()
    check(sha256(pins).hexdigest() == SOURCE_HASH, 'Wrong source inventory')
    hashes = {n: h for n, _, role, _, h in csv.reader(StringIO(pins.decode()), delimiter='\t')
              if role == 'source'}
    check(owners <= hashes.keys(), 'Missing source pin')
    if source_root:
        headers = set()
        for owner in sorted(owners):
            data = source_root.joinpath(*owner.split('.')).with_suffix('.lean').read_bytes()
            check(sha256(data).hexdigest() == hashes[owner], f'Wrong source for {owner}')
            for line in re.findall(r'(?m)^(?:public )?import (.+)$', data.decode('utf-8-sig')):
                for name in line.partition('--')[0].split():
                    if name in owners and name != owner:
                        headers.add((owner, name))
        check(headers == edges, f'Header mismatch {sorted(headers ^ edges)}')
        print('94 source hashes and 161 direct import edges matched.')
    consumers = {k: set() for k in owners}
    for a, b in edges:
        consumers[b].add(a)
    return consumers


def reach(start, graph):
    """Count each vertex once, even on cycles. Do not count start itself."""
    seen = {start}
    stack = [start]
    while stack:
        new = graph[stack.pop()] - seen
        seen.update(new)
        stack.extend(new)
    seen.remove(start)
    return seen


def percentiles(values):
    """Numerators for midpoint percentiles, common denominator 2N."""
    out, below = {}, 0
    for value, count in sorted(Counter(values).items()):
        out[value] = 2 * below + count
        below += count
    return out


def body_cuts(data, deps, targets, tensor, all_cuts):
    """Propagate 3,555 walks in parallel, one set bit per experiment."""
    keys = sorted(targets)
    all_bits = (1 << len(keys)) - 1
    bit = {k: 1 << j for j, k in enumerate(keys)}
    root = next(k for k in data if data[k]['name'] == Mapping.ROOT)
    types = {k: Mapping.indices(r['type']) for k, r in data.items()}
    reached = dict.fromkeys(data, 0)
    reached[root] = all_bits
    queue = deque([root])
    pending = {root}
    while queue:
        i = queue.popleft()
        pending.remove(i)
        # Only the selected theorem loses its additional (proof-only) edges.
        body = reached[i] & ~bit.get(i, 0)
        for j in deps[i]:
            value = reached[i] if j in types[i] else body
            extra = value & ~reached[j]
            if extra:
                reached[j] |= extra
                if j not in pending:
                    queue.append(j)
                    pending.add(j)
    lost = {k: set() for k in keys}
    for i, mask in reached.items():
        missing = all_bits ^ mask
        while missing:
            flag = missing & -missing
            lost[keys[flag.bit_length()-1]].add(i)
            missing ^= flag
    check(all(k not in lost[k] for k in keys), 'Supplied declaration disappeared')
    # Compare whole sets with separate single-experiment walks on the largest cuts,
    # evenly spaced IDs, and the explicit compression bridge.
    probes = set(sorted(keys, key=lambda k: -len(lost[k]))[:15] + keys[::200])
    probes.update(k for k in keys if data[k]['name'].endswith('.PatchImpliesCompression.assemblyStep'))
    if all_cuts:
        probes = targets
    for k in sorted(probes):
        seen = reach(root, {**deps, k: types[k]}) | {root}
        check(data.keys() - seen == lost[k], f'Body cut mismatch at {k}')
    print(len(probes), 'single-cut walks matched the simultaneous calculation.')
    return {k: (len(v), len(v & tensor)) for k, v in lost.items()}


def assign(rows, prefix):
    field = prefix + 'key'
    rows.sort(key=lambda r: (-r[field], r['name']))
    previous = None
    for index, r in enumerate(rows):
        if previous != r[field]:
            previous = r[field]
            rank = index + 1
            tier = TIERS[sum(100*index < threshold*len(rows) for threshold in (5, 20, 50))]
        r[prefix+'rank'] = rank
        r[prefix+'tier'] = tier


def classify(rows):
    # A direct user from another owner is counted once in cross_users.
    # The owner's own users are excluded only for the two cross_* columns.
    keys = ['support', 'downstream', 'cut', 'users', 'user_owners', 'cross_users', 'importers']
    p = {k: percentiles(r[k] for r in rows) for k in keys}
    n = len(rows)
    for r in rows:
        s, d, loss, u, o, c, a = [p[k][r[k]] for k in keys]
        magnitude = 2*u + o + c + a
        r['scale_pct'] = f'{50*s/n:.6f}'
        r['downstream_pct'] = f'{50*d/n:.6f}'
        r['cut_pct'] = f'{50*loss/n:.6f}'
        r['impact_pct'] = f'{25*(d+loss)/n:.6f}'
        r['magnitude_pct'] = f'{10*magnitude/n:.6f}'
        # Keep an integer key for all comparisons. No rounded score affects rank.
        r['original_key'] = 30*s + 30*d + 8*magnitude
        r['original_score'] = f"{r['original_key']/(2*n):.6f}"
        r['key'] = 30*s + 15*(d+loss) + 8*magnitude
        r['score'] = f"{r['key']/(2*n):.6f}"
        r['cut_key'] = r['cut']
    for prefix in ('cut_', 'original_', ''):
        assign(rows, prefix)


def rank(source_root, all_cuts=False):
    text, _ = Mapping.render(HERE / BASE)
    check(text == (HERE / 'Mapping.tsv').read_text(encoding='utf-8'), 'Mapping.tsv differs from graph')
    data = {int(r['id']): r for r in csv.DictReader(StringIO(text), delimiter='\t')}
    deps = {k: Mapping.indices(r['type']) | Mapping.indices(r['additional']) for k, r in data.items()}
    users = {k: Mapping.indices(r['users']) for k, r in data.items()}
    check({(i, j) for i in deps for j in deps[i]} == {(j, i) for i in users for j in users[i]},
          'Reverse links disagree')
    tensor = {k for k in data if data[k]['owner'].startswith(Mapping.PREFIX)}
    theorems = {k for k in data if data[k]['kind'] == 'theorem'}
    targets = tensor & theorems
    check(len(targets) == 3555, 'Wrong theorem census')
    owners = {data[k]['owner'] for k in tensor}
    imports = read_imports(owners, source_root)
    cuts = body_cuts(data, deps, targets, tensor, all_cuts)
    rows = []
    for k in sorted(targets):
        item = data[k]
        owner = item['owner']
        support = reach(k, deps)
        downstream = reach(k, users) & theorems
        external = {j for j in users[k] if data[j]['owner'] != owner}
        path, j = set(), k
        while data[j]['parent']:
            check(j not in path, 'Cycle in parent pointers')
            path.add(j)
            j = int(data[j]['parent'])
        check(data[j]['name'] == Mapping.ROOT and j in downstream, 'Missing price_pair path')
        rows.append(dict(item, depth=len(path), support=len(support), tensor_support=len(support & tensor),
                         downstream=len(downstream), tensor_downstream=len(downstream & targets),
                         users=len(users[k]), user_owners=len({data[j]['owner'] for j in users[k]}),
                         cross_users=len(external), cross_owners=len({data[j]['owner'] for j in external}),
                         importers=len(imports[owner]), cut=cuts[k][0], tensor_cut=cuts[k][1]))
    classify(rows)
    groups = defaultdict(list)
    for r in rows:
        groups[r['owner']].append(r)
    families = {data[k]['owner']: data[k]['group'] for k in tensor}
    summary = []
    for m in sorted(owners):
        group = groups[m]
        counts = Counter(r['tier'] for r in group)
        summary.append(dict(owner=m, group=families[m], theorems=len(group),
                            **{t.lower()+'s': counts[t] for t in TIERS},
                            importers=len(imports[m]), importer_names=','.join(sorted(imports[m])),
                            leader_id=group[0]['id'] if group else ''))
    return rows, summary


def table(fields, rows):
    out = StringIO()
    writer = csv.DictWriter(out, fields, delimiter='\t', lineterminator='\n', extrasaction='ignore')
    writer.writeheader()
    writer.writerows(rows)
    return out.getvalue()


def run():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--write', action='store_true', help='regenerate the two TSV files')
    parser.add_argument('--source-root', type=Path, help='also compare the pinned Lean files under this root')
    parser.add_argument('--all-cuts', action='store_true', help='also check every cut with an individual walk')
    args = parser.parse_args()
    rows, summary = rank(args.source_root, args.all_cuts)
    for name, content in [('Ranking.tsv', table(FIELDS, rows)), ('RankOwners.tsv', table(OWNER_FIELDS, summary))]:
        path = HERE / name
        if args.write:
            path.write_bytes(content.encode())
        else:
            check(path.read_bytes() == content.encode(), f'Stale {name}')
    print(len(rows), 'theorems across', len(summary), 'mapped owners', dict(Counter(r['tier'] for r in rows)))


if __name__ == '__main__':
    run()
