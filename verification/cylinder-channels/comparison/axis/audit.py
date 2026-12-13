"""Validate stock and selected AxisCylinder receipts, or recompute from Lean outputs.

A normal run checks published records only. For a new run, give --graph
and --fresh on the corresponding build. --check-run compares the results
without modifying the records. --record is deliberately explicit.
"""
import argparse
from collections import Counter, deque
import hashlib
import json
from pathlib import Path

BASE = Path(__file__).resolve().parent
E = BASE / 'evidence'
PREVIOUS = BASE.parent / 'positive' / 'evidence'
TARGET = 'FieldTarget.PrimePairs.AxisCylinder.supplied_erh'
ALLOWED = ['Classical.choice', 'Quot.sound', 'propext']
OAI = 'OAI.NumberTheory.ExtendedRiemannHypothesis.'


def read(p):
    return json.loads(p.read_text(encoding='utf8'))


def text_hash(p):
    return hashlib.sha256(p.read_text(encoding='utf8').encode()).hexdigest()


def digest_pairs(rows):
    data = hashlib.sha256()
    for pair in sorted(rows):
        s = json.dumps(pair, ensure_ascii=False, separators=(',', ':'))
        data.update((s + '\n').encode())
    return data.hexdigest()


def upstream(modules):
    return {m for m in modules if m.startswith('OAI.')}


def reachable(g, root):
    todo = [root]
    seen = set()
    while todo:
        n = todo.pop()
        if n not in seen and n in g:
            seen.add(n)
            todo.extend(g[n])
    return seen


def imported(selected):
    data = read(E / 'sources.json')
    assert data['target'] == TARGET
    g = read(E / 'imports.json')
    if selected:
        g.update({m: v['imports'] for m, v in data['selected'].items()})
    return reachable(g, 'AxisCylinder')


def previous():
    data = read(PREVIOUS / 'sources.json')
    g = {m: v['imports'] for m, v in data['modules'].items()}
    ref = read(PREVIOUS / 'focused.json')
    t = ref['targets'][0]
    assert t['target'] == 'FieldTarget.PrimePairs.FocusedCylinder.supplied_erh'
    return upstream(reachable(g, 'FocusedCylinder')), upstream(t['modules']), ref['denyNames']


def exclusions():
    return sorted(set(previous()[2]) | {
        'FieldTarget.PrimePairs.FocusedCylinder.supplied_erh',
        'FieldTarget.OrbitReciprocity.analytic',
        'FieldTarget.OrbitReciprocity.of_l_theory',
        'FieldTarget.OrbitFocused.from_inputs',
        'FieldTarget.OrbitPrices.bounded',
        'FieldTarget.OrbitUnitHigh.extend',
        'FieldTarget.OrbitSchedule.wide',
        'FieldTarget.OrbitFrob.chebotarev',
        OAI + 'Price.Height.heightObstruction',
    })


def watch():
    pairs = 'AxisRoute.conclusion AxisRoute.strip AxisRoute.cylinder AxisRoute.checks AxisRoute.rational ' \
            'AxisRoute.lift_of_exact AxisRoute.lift_layer AxisRoute.matrices CylinderERH.reverse ' \
            'CylinderDet.exact_scale_pass CylinderCertified.of_checks'
    field = 'AxisSignal.signal AxisSignal.simultaneous AxisLayer.analytic AxisMean.select ' \
            'AxisColor.pack AxisColor.pick AxisGaussian.pass AxisGaussian.weighted_abs ' \
            'AxisControl.raw AxisControl.upper AxisControl.lower AxisControl.recover AxisInterior.revisit ' \
            'AxisGrowth.impossible AxisGrowth.prevent_regular AxisBarrier.supply AxisPrice.at_embedding ' \
            'AxisPrice.field_price AxisPrice.individual AxisPrice.stages AxisPrice.finite_pair ' \
            'AxisPrice.radius AxisPrice.cutoff_mean OrbitAnalyticTurn.turn'
    imported_names = 'hasDigitPrimes Primes.hecke_hasResidues Fan.splitting Resonance.pulse'
    cft = 'Char.locallyConstant Hecke.mem_ann Hecke.euler_one Hecke.eventually_unramified Hecke.L_order_proof'
    return (['FieldTarget.PrimePairs.' + n for n in pairs.split()]
            + ['FieldTarget.' + n for n in field.split()]
            + ['CylinderBand.Twelve.row_dot', 'SuperZeta.Moments.observations_exist']
            + [OAI + n for n in imported_names.split()]
            + ['OAI.NumberTheory.Transcendence.Arith.CFT.' + n for n in cft.split()])


def comparison(loaded, used):
    old_loaded, old_used, _ = previous()
    return {
        k: {'before': len(old), 'after': len(new), 'removed': sorted(old - new),
            'added': sorted(new - old)}
        for k, old, new in [('imports', old_loaded, loaded), ('proof', old_used, used)]
    }


def trace(path, selected):
    names, modules, body, kinds = [], [], [], []
    with path.open(encoding='utf8') as stream:
        assert sorted(json.loads(next(stream))) == ALLOWED
        loaded = set(json.loads(next(stream)))
        assert upstream(loaded) == upstream(imported(selected))
        assert imported(selected) <= loaded
        seen = {0}
        for i, line in enumerate(stream):
            n, m, kind, edges, values = json.loads(line)
            assert i in seen and m in loaded and set(values) <= set(edges)
            assert kind == 'theorem' or not values
            seen.update(edges)
            names.append(n)
            modules.append(m)
            kinds.append(kind)
            body.append(values)
    assert seen == set(range(len(names)))
    assert (names[0], modules[0], kinds[0]) == (TARGET, 'AxisCylinder', 'theorem')
    assert sorted(n for n, k in zip(names, kinds) if k == 'axiom') == ALLOWED
    index = {n: i for i, n in enumerate(names)}
    assert len(index) == len(names)
    assert not set(index).intersection(exclusions()), set(index).intersection(exclusions())
    # A chain must use the value of each preceding theorem. No dependency
    # confined to a type or to a definition body can create a step here.
    pred = {0: -1}
    todo = deque([0])
    while todo:
        i = todo.popleft()
        for j in body[i]:
            if j not in pred:
                pred[j] = i
                todo.append(j)
    chains = {}
    for n in watch():
        i = index[n]
        assert i in pred and kinds[i] == 'theorem', n
        steps = []
        while i >= 0:
            steps.append([names[i], modules[i]])
            i = pred[i]
        chains[n] = steps[::-1]
    counts = Counter(modules)
    proof = upstream(counts)
    report = dict(
        target=TARGET, build='selected' if selected else 'stock',
        axioms=ALLOWED, excluded=exclusions(), violations=[],
        traceSha256=text_hash(BASE / 'AxisPaths.lean'),
        closureDigest=digest_pairs(zip(names, modules)),
        declarations=len(names), moduleCount=len(counts), upstreamNames=sum(counts[m] for m in proof),
        upstreamProof={m: counts[m] for m in sorted(proof)},
        comparison=comparison(upstream(loaded), proof),
        supplierSha256=text_hash(BASE.parents[1] / 'source' / 'CylinderTwelve.lean'),
        paths=len(chains))
    return report, chains


def log_check(info, log, report, recorded=True):
    assert info['status'] == 'PASS' and info['exitCode'] == 0 and info['LEAN_NUM_THREADS'] == 1
    assert info['axioms'] == ALLOWED
    compiler = read(E / 'sources.json')['compiler']
    assert 'version 4.35.0,' in info['version'] and compiler.split('commit ')[1].split(',')[0] in info['version']
    if recorded:
        assert info['version'] == compiler
    assert hashlib.sha256(log.encode()).hexdigest() == info['log']
    n = report['declarations']
    assert n == info['closureCount'] and report['moduleCount'] == info['moduleCount']
    assert info['closureDigest'] == report['closureDigest']
    lines = log.splitlines()
    assert lines[:3] == [f'CLOSURE {n} GROUP_ENQUEUES 0', f'REPLAY {n - 3} TRUST 0', 'REPLAY_DONE']
    assert sorted(lines[3:-1]) == ['AXIOM ' + a for a in ALLOWED]
    expected = f"FINAL {info['finalCount']} ROOT {TARGET} TYPE ExtendedRiemannHypothesis.Statement BODY_EQUAL"
    assert lines[-1] == info['rootCheck'] == expected
    for k, name in [('driver', 'Fresh.lean'), ('script', 'fresh_replay.py'), ('helper', 'dependencies.py')]:
        # Two working copies had a terminal CRLF. The receipt stores byte hashes.
        src = (BASE.parent / 'audit' / name).read_text(encoding='utf8')
        endings = (src, src.removesuffix('\n') + '\r\n', src.replace('\n', '\r\n'))
        assert info['inputs'][k] in {hashlib.sha256(x.encode()).hexdigest() for x in endings}
    prefix = 'selected-' if report['build'] == 'selected' else ''
    build = read(E / (prefix + 'build.json'))
    if recorded:
        assert info['inputs']['root']['AxisCylinder']['AxisCylinder.olean'] == build['objects']['AxisCylinder']


def receipt(folder, report):
    info = read(folder / 'fresh_receipt.json')
    info.pop('command')
    log = (folder / 'fresh_run.log').read_text(encoding='utf8')
    closure = folder / 'fresh_closure.ndjson'
    with closure.open('rb') as stream:
        assert hashlib.file_digest(stream, 'sha256').hexdigest() == info['closureSha256']
    with closure.open(encoding='utf8') as stream:
        info['closureDigest'] = digest_pairs(json.loads(line) for line in stream)
    return info, log


def check(report, chains, info, log, selected, recorded=True):
    assert report['target'] == TARGET and report['axioms'] == ALLOWED
    assert report['build'] == ('selected' if selected else 'stock')
    assert not report['violations'] and report['excluded'] == exclusions()
    assert report['traceSha256'] == text_hash(BASE / 'AxisPaths.lean')
    proof = report['upstreamProof']
    imports = imported(selected)
    assert set(proof) <= upstream(imports) and all(k > 0 for k in proof.values())
    assert sum(proof.values()) == report['upstreamNames']
    assert comparison(upstream(imports), set(proof)) == report['comparison']
    assert not report['comparison']['proof']['added'] and report['comparison']['proof']['removed']
    if selected:
        assert not report['comparison']['imports']['added']
        assert report['comparison']['imports']['removed']
    assert report['supplierSha256'] == text_hash(BASE.parents[1] / 'source' / 'CylinderTwelve.lean')
    assert set(chains) == set(watch()) and len(chains) == report['paths']
    for n, steps in chains.items():
        assert steps[0] == [TARGET, 'AxisCylinder'] and steps[-1][0] == n
        assert all(m in imports or m == 'CylinderTwelve' for _, m in steps), n
        assert all(m in proof for _, m in steps if m.startswith('OAI.'))
    log_check(info, log, report, recorded)


def process(selected, args=None):
    prefix = 'selected-' if selected else ''
    paths = [E / (prefix + s) for s in ('report.json', 'values.json', 'replay.json', 'replay.log')]
    if args:
        report, chains = trace(args.graph, selected)
        info, log = receipt(args.fresh, report)
        check(report, chains, info, log, selected, recorded=args.record)
        if args.record:
            for path, val in zip(paths, (report, chains, info)):
                path.write_text(json.dumps(val, ensure_ascii=False, sort_keys=True, indent=2) + '\n',
                                encoding='utf8', newline='\n')
            paths[-1].write_text(log, encoding='utf8', newline='\n')
        else:
            stored = read(paths[0])
            # Compare the entire set of reachable (name,module) pairs. When
            # several shortest paths are possible, their order can vary.
            assert stored == report
            print('Regenerated graph and fresh replay agree with the published closure.')
    entries = [read(p) for p in paths[:3]]
    check(*entries, paths[-1].read_text(encoding='utf8'), selected)
    r = entries[0]
    print('AXIS_RECORD_PASS', r['build'], r['target'], r['declarations'], 'declarations,',
          len(r['upstreamProof']), 'OAI proof modules,', r['comparison']['imports']['after'],
          'OAI imports,', r['paths'], 'paths,', len(r['excluded']), 'exclusions')


def main():
    if not __debug__:
        raise RuntimeError('Enable assertions')
    parser = argparse.ArgumentParser(description=__doc__)
    group = parser.add_mutually_exclusive_group()
    group.add_argument('--record', action='store_true')
    group.add_argument('--check-run', action='store_true')
    parser.add_argument('--graph', type=Path, help='graph.ndjson from AxisPaths.lean')
    parser.add_argument('--fresh', type=Path, help='directory containing fresh_receipt.json')
    parser.add_argument('--selected', action='store_true')
    args = parser.parse_args()
    if args.record or args.check_run:
        if not (args.graph and args.fresh):
            parser.error('Both --graph and --fresh are required')
        process(args.selected, args)
    elif args.graph or args.fresh or args.selected:
        parser.error('Use --check-run or --record for a new run')
    else:
        process(False)
        process(True)
        import subprocess
        import sys
        subprocess.run([sys.executable, '-B', '-X', 'utf8', BASE / 'atlas.py'], check=True)


if __name__ == '__main__':
    main()
