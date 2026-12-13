"""Compute the OpenAI modules reached only below individual calls in the Lean trace.

The input must be the graph produced by the packed proof. Use
python -B -X utf8 module_routes.py <signed-graph.ndjson> <report.json> <out.json>
The output measures this graph. New implementations can have different dependencies.
"""
from collections import Counter
from pathlib import Path
import hashlib
import json
import sys


def digest(rows):
    h = hashlib.sha256()
    for x in sorted(rows):
        h.update((json.dumps(x, ensure_ascii=False, separators=(',', ':')) + '\n').encode('utf8'))
    return h.hexdigest()


def coverage(start, graph, stop=None):
    stack = [start]
    seen = set()
    while stack:
        i = stack.pop()
        if i in seen:
            continue
        seen.add(i)
        if i != stop:
            stack.extend(graph[i])
    return seen


def by_entry(b, names, owners, graph, all_modules):
    # Keep b and disconnect its outgoing references. Identify every module
    # where no defining declaration remains above or outside b.
    bypass = coverage(0, graph, b)
    only = all_modules.difference(owners[i] for i in bypass)
    detail = {m: [] for m in sorted(only)}
    for start in graph[b]:
        if start in bypass:
            continue
        stack = [start]
        seen = set()
        hits = set()
        while stack:
            i = stack.pop()
            if i in seen or i in bypass:
                continue
            seen.add(i)
            if owners[i] in only:
                hits.add(owners[i])
            stack.extend(graph[i])
        for m in hits:
            detail[m].append(names[start])
    assert all(detail.values())
    groups = Counter(v[0] for v in detail.values() if len(v) == 1)
    multiple = sum(len(v) > 1 for v in detail.values())
    return dict(onlyThrough=len(only), entries=dict(groups.most_common()), multiple=multiple,
                modules={k: sorted(v) for k, v in detail.items()})


def main(trace, proof, out):
    report = json.loads(proof.read_text('utf8'))
    with trace.open(encoding='utf8') as lines:
        assert sorted(json.loads(next(lines))) == report['axioms']
        loaded = set(json.loads(next(lines)))
        rows = [json.loads(line) for line in lines]
    names, owners, kinds, graph, _ = zip(*rows)
    index = {n: i for i, n in enumerate(names)}
    assert set(owners) <= loaded
    assert names[0] == report['target'] and len(index) == len(rows)
    assert digest(zip(names, owners)) == report['closureDigest']
    assert len(coverage(0,graph)) == len(rows)
    oai = {m for m in owners if m.startswith('OAI.')}
    assert oai == set(report['atlas']['targets']) <= loaded
    assert len(rows) == report['parts']['supplied_erh']['declarations']
    targets = ['AxisCollision.wins', 'AxisSigned.provided', 'AxisSigned.sufficient',
               'AxisResonance.digit', 'AxisResonance.pulse', 'OrbitJob.digit',
               'AxisReflection.splitting', 'AxisPrice.at_embedding', 'AxisPrice.at_identity',
               'AxisPrice.field_price', 'AxisPrice.thermalize', 'AxisPrice.laws',
               'OrbitContext.from_circuits', 'AxisSparse.signal', 'AxisCofinal.control']
    targets += ['_private.AxisPriceLaws.0.FieldTarget.AxisPrice.noCrossing',
                'OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.mirrorBound',
                'OAI.NumberTheory.ExtendedRiemannHypothesis.spectralPrice',
                'OAI.NumberTheory.ExtendedRiemannHypothesis.hasDigitPrimes',
                'AxisCollision.uniform']
    detailed = {}
    for short in targets:
        n = 'FieldTarget.' + ('PrimePairs.' if short.startswith('AxisSparse.') else '') + short
        if short.startswith(('OAI.', '_private.')):
            n = short
        assert kinds[index[n]] == 'theorem'
        data = by_entry(index[n], names, owners, graph, oai)
        detailed[n] = data
        print(short, data['onlyThrough'], 'multiple', data['multiple'],
              'top', [(k.split('.')[-2]+'.'+k.split('.')[-1], v) for k, v in list(data['entries'].items())[:4]])
    assert detailed['FieldTarget.AxisCollision.wins']['modules'] == report['constructionEntries']
    assert set(detailed['FieldTarget.AxisSigned.provided']['modules']) == set(report['split']['providedOnly'])
    assert set(detailed['FieldTarget.AxisSigned.sufficient']['modules']) == set(report['split']['sufficientOnly'])
    assert set(detailed['FieldTarget.AxisPrice.laws']['modules']).isdisjoint(
        detailed['FieldTarget.AxisResonance.pulse']['modules'])
    with trace.open('rb') as f:
        trace_hash = hashlib.file_digest(f, 'sha256').hexdigest()
    result = dict(root=names[0], closureDigest=report['closureDigest'],
                  traceHash=trace_hash, count=len(oai), cuts=detailed)
    out.write_text(json.dumps(result, indent=2, ensure_ascii=False, sort_keys=True)+'\n', encoding='utf8')


if __name__ == '__main__':
    if len(sys.argv) != 4 or not __debug__:
        raise SystemExit(__doc__)
    main(*map(Path,sys.argv[1:]))
