"""Audit archived reachability and replayed paths with type references retained."""
from collections import deque
from pathlib import Path
from hashlib import sha256
import argparse
import csv
import gzip
import json
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import Mapping

A, B, ROOT = Mapping.MATRIX, Mapping.LOCAL, Mapping.ROOT
CHOOSE = 'OrbArithmetic.price_exists'
RECEIVER = 'OrbArithmetic.ByChain.receiver'
HISTORICAL = [ROOT, A, B, CHOOSE, RECEIVER, 'OrbArithmetic.ByChain.statement',
              'OrbArithmetic.Sharp.all_intervals', 'PrimeOrb.LipschitzTest.all_bases',
              'PrimeOrb.Separation.same_sextic', 'PrimeOrb.Embedded.statement',
              'OrbArithmetic.ByOrbit.statement', 'OrbArithmetic.Common.swept_statement',
              'OrbArithmetic.Points.analytic_joint', 'OrbArithmetic.Horizon.test']
CUTS = [('as built', ()), ('matrix', (A,)), ('local', (B,)), ('both', (A, B)),
        ('existence', (CHOOSE,)), ('pair', (ROOT,))]


def check(ok, msg):
    if not ok:
        raise ValueError(msg)


class Graph:
    def __init__(self, lines, residents):
        self.records = lines
        self.ids = {r[1]: i for i, r in enumerate(lines)}
        self.stop = {self.ids[n] for n in residents}
        self.full = [Mapping.indices(r[4]) for r in lines]
        self.types = [Mapping.indices(r[5]) for r in lines]
        self.tensor = {i for i, r in enumerate(lines) if r[0].startswith(Mapping.PREFIX)}
        self.unsafe = {i for i, r in enumerate(lines) if r[3] != 'false'}
        check(len(self.ids) == len(lines), 'Duplicate names')
        check(all(a <= b for a, b in zip(self.types, self.full)), 'Missing type edges')

    def visit(self, seeds, cut=(), keep=True):
        stop, full, types = self.stop, self.full, self.types
        supplied = {self.ids[n] for n in cut}
        unseen = [self.ids[n] for n in seeds]
        found = set()
        while unseen:
            i = unseen.pop()
            if i in found or i in stop:
                continue
            found.add(i)
            if i not in supplied:
                unseen.extend(full[i])
            elif keep:
                unseen.extend(types[i])
        check(not (self.unsafe & found), 'Reached partial or unsafe name')
        return found

    def names(self, ids):
        return {self.records[i][1] for i in ids}

    def counts(self, ids):
        ts = ids & self.tensor
        return (len(ids), len(ts), len({self.records[i][0] for i in ts}))

    def paths(self, start, goals):
        ids, rec = self.ids, self.records
        queue = deque([ids[start]])
        pred = {ids[start]: None}
        while queue:
            i = queue.popleft()
            for j in sorted(self.full[i] - self.stop, key=lambda x: rec[x][1]):
                if j not in pred:
                    pred[j] = i
                    queue.append(j)
        result = {}
        for n in goals:
            if n not in ids or ids[n] not in pred:
                continue
            j = ids[n]
            route = []
            while j is not None:
                i = pred[j]
                route.append([rec[j][1], 'root' if i is None else
                              'type' if j in self.types[i] else 'additional'])
                j = i
            result[n] = route[::-1]
        return result


def archived():
    root = HERE / 'orb-reinforce28/clients-Final'
    lines, _, _ = Mapping.read(root)
    return Graph(lines, (root/'resident.txt').read_text(encoding='utf-8-sig').splitlines())


def measure(g):
    sets, counts = {}, {}
    for n in HISTORICAL:
        counts[n] = {}
        for label, supplied in CUTS:
            s = g.visit([n], supplied)
            sets[n, label] = s & g.tensor
            counts[n][label] = g.counts(s)
    a, b, both, price, receiver = [sets[n, 'as built'] for n in [A, B, CHOOSE, ROOT, RECEIVER]]
    check(price == both == a | b, 'Price split')
    check(price <= receiver and len(receiver-price) == 4, 'Receiver difference')
    retained = g.visit([ROOT], (A, B)) - g.visit([ROOT], (A, B), False)
    return counts, {'intersection': len(a & b), 'restored': g.counts(retained),
                    'extra': sorted(g.names(receiver-price))}


def baseline():
    g = archived()
    counts, details = measure(g)
    check(counts[ROOT]['as built'] == (8455, 5250, 94), 'Price baseline')
    check(counts[ROOT]['both'] == (848, 133, 8), 'Double cut')
    check(details['intersection'] == 32 and details['restored'][:2] == (31, 10), 'Type edges')
    buff = ['root\tsupply\tproject\ttensor\towners']
    for name, data in counts.items():
        for label, row in data.items():
            buff.append('\t'.join([name, label, *map(str, row)]))
    return '\n'.join(buff)+'\n', details

def compare(folder, targets, out):
    """Read only the graph produced by the fresh replay, with that replay's residents."""
    raw = (folder/'graph.tsv').read_bytes()
    rows = [s.split('\t') for s in raw.decode('utf-8-sig').splitlines()]
    residents = (folder/'resident.txt').read_text().splitlines()
    g = Graph(rows, residents)
    project = set((folder/'project.txt').read_text().splitlines())
    check(g.names(g.visit(targets)) == project, 'Python and Lean disagree on project union')
    owners = {r[1]: r[0] for r in rows}
    for n, owner in targets.items():
        if owner:
            check(owners[n] == owner, f'Wrong owner for {n}')
    counts, details = measure(g)
    check((counts, details) == measure(archived()), 'Changed historical counts')
    goals = [ROOT, A, B, CHOOSE, 'PrimeOrb.Four.pair', 'PrimeOrb.Four.of_order_failure',
             'PrimeOrb.Integer.lattice', 'PrimeOrb.Descent.failed_patch', 'PrimeOrb.Tight.windows',
             'FieldTarget.RootedPrice.obstruction', 'FieldTarget.RootedPrice.nonTree',
             'FieldTarget.AxisResidue.dyadic','OrbArithmetic.reduction',
             'OrbArithmetic.Sharp.sharp_window', 'OrbArithmetic.Horizon.test']
    diagonal = Mapping.PREFIX + 'Diagonal.'
    old = [diagonal+n+'.assemblyStep' for n in ('PatchImpliesCompression','CompressionImpliesPhaseA',
            'Recut','NoCrossing','CrossingImpliesPatch','Host','HasSeparator')]
    goals.extend(old)
    historical = g.names(g.visit([ROOT]) & g.tensor)
    report = {'graph_sha256': sha256(raw).hexdigest(), 'residents': len(residents),
              'project_union': len(project), 'historical': counts, 'details': details, 'roots': {}}
    for n in sorted(k for k, owner in targets.items() if owner):
        reached = g.visit([n])
        tensor = g.names(reached & g.tensor)
        item = dict(zip(['project','tensor','owners'], g.counts(reached)))
        item.update(owner=owners[n], shared_with_price=len(tensor & historical),
                    absent_from_price=len(tensor-historical),
                    omitted_from_price=len(historical-tensor))
        if n.split('.')[-1] in {'statement','windows','pair','upper','endpoint','lower','six',
                                  'seventh','twelve','supported','from_pair','split','obstruction',
                                  'sixth','failure','no_crossing','of_order_failure','rational'}:
            item['paths'] = g.paths(n, goals)
        report['roots'][n] = item
        if n.startswith(('PrimeOrb.Integer.', 'PrimeOrb.Descent.', 'PrimeOrb.Tight.', 'PrimeOrb.Direct.')):
            excluded = [A, B, ROOT, CHOOSE, *old[:5]]
            check(not set(excluded).intersection(g.names(reached)), f'Old supplier leaked into {n}')
        if n in {'PrimeOrb.Four.statement','PrimeOrb.Four.pair','PrimeOrb.Four.split',
                 'PrimeOrb.Compare.from_pair','PrimeOrb.Schedule.statement'}:
            check(not {ROOT,A,B,CHOOSE}.intersection(g.names(reached)), f'Old price used in {n}')
        if n == 'PrimeOrb.Integer.statement':
            check(set([*old[5:], 'PrimeOrb.Descent.failed_patch', 'PrimeOrb.Tight.windows',
                       'FieldTarget.AxisResidue.dyadic']).issubset(g.names(reached)), 'Missing joined inputs')
    prices = [ROOT, 'PrimeOrb.Schedule.pair', 'PrimeOrb.Integer.pair',
              'PrimeOrb.Direct.pair', 'PrimeOrb.Four.pair']
    for n in prices:
        reached = g.visit([n])
        names = g.names(reached & g.tensor)
        print('PAIR_LEDGER', n, 'project/tensor/owners', g.counts(reached),
              'shared',len(names & historical),'omitted',len(historical-names),
              'added',len(names-historical),flush=True)
    for n in ['PrimeOrb.Direct.cannot_buy','PrimeOrb.Direct.pair']:
        closure = g.names(g.visit([n]))
        check('FieldTarget.RootedPrice.direct' not in closure and
              'FieldTarget.RootedPrice.cannot_buy' not in closure, f'Reused rational route {n}')
        check(('FieldTarget.AxisResidue.dyadic' in closure)==n.endswith('.pair'),
              f'Unexpected residue dependency {n}')
    print('GRAPH_DIGEST',report['graph_sha256'],flush=True)
    for name in ['graph.tsv','resident.txt','project.txt','outside.txt','modules.tsv','imports.tsv']:
        (out/('comparison-'+name+'.gz')).write_bytes(gzip.compress((folder/name).read_bytes(),mtime=0))
    (out/'Comparison.json').write_text(json.dumps(report,sort_keys=True,indent=1)+'\n')
    print('Rebuilt supplier counts', counts[ROOT], details)
    print('Connected routes', {k:v['tensor'] for k,v in report['roots'].items() if k.endswith('.statement')})
    return report


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--write',action='store_true')
    args = parser.parse_args()
    output, meta = baseline()
    dst = HERE/'PricePaths.tsv'
    if args.write:
        dst.write_bytes(output.encode())
    else:
        check(dst.read_bytes() == output.encode(), 'Stale path matrix')
    print('Archived import closure matched', meta)
