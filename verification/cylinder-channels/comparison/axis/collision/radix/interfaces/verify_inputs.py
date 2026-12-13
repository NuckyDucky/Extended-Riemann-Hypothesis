"""Check the two-input AxisInterfaces proof, or rebuild with --upstream, --prepare and --build."""
from collections import Counter
from pathlib import Path
import sys

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import records
from records import common, digest, inputs, p, signed

E = HERE / 'evidence'
ROOT = 'AxisInterfaces'
TARGET = 'FieldTarget.AxisSigned.of_mirror_noCrossing'
NC = 'OAI.NumberTheory.Transcendence.Tensor.Diagonal.NoCrossing'
MB = signed.ERH + 'Reflection.Mirror.MirrorBound'
RESULT = 'ExtendedRiemannHypothesis.Statement'
MIRROR = signed.ERH + 'Reflection.Mirror.mirrorBound'
CROSSING = '_private.AxisPriceLaws.0.FieldTarget.AxisPrice.noCrossing'
REPLACED = {'AxisPriceLaws', 'AxisPriceFinite', 'AxisPriceField', 'AxisResonance',
            'AxisCollision', 'AxisBudget', 'AxisCofinal', 'AxisSigned'}
EXCLUDE = sorted(set(signed.exclude()) | {signed.TARGET, MIRROR, CROSSING})
WATCH = signed.wanted() + p.WATCH + ['FieldTarget.AxisPrice.laws', 'FieldTarget.AxisPrice.field_price']
LABEL = 'axisInputs'
DRIVER = 'InterfacePaths.lean'
GRAPH = 'interfaces-graph.ndjson'
DECLS, MODULES, PROOF = 158684, 5329, 668
TYPE = f'{NC} -> {MB} -> {RESULT}'
REQUIRED = {NC, MB, RESULT}


def sources(upstream=None, recipe=None):
    prior, files, parent = p.sources(upstream, recipe)
    assert parent == common.read(p.E / 'manifest.json')
    g = common.read(common.E / 'imports.json')
    g.update({n: s['imports'] for n, s in common.read(common.E / 'sources.json')['selected'].items()})
    g.update(common.read(signed.E / 'manifest.json')['imports'])
    g.update(parent['imports'])
    files[ROOT] = inputs.read(HERE / 'AxisInterfaces.lean')
    g[ROOT] = inputs.imports(files[ROOT])
    names = common.reachable(g, ROOT)
    assert names - set(prior) == {ROOT}
    assert set(prior) - names - common.upstream(prior) == REPLACED
    assert len(names) == 871 and len(common.upstream(names)) == 703
    assert set(g[ROOT]) <= names
    # Retained modules have identical imports and already occur in topological order.
    order = [n for n in prior if n in names] + [ROOT]
    manifest = dict(root=ROOT, target=TARGET, imports=g[ROOT], imported=len(order),
                    upstreamImports=len(common.upstream(order)), replaced=sorted(REPLACED),
                    removedImports=sorted(common.upstream(prior) - names),
                    parent=common.text_hash(p.E / 'manifest.json'),
                    parentReport=common.text_hash(p.E / 'report.json'),
                    sources={n: common.text_hash(HERE / n) for n in
                             ['AxisInterfaces.lean', 'InterfacePaths.lean', 'module_routes.py', 'routes.json']})
    return order, files, manifest


def removed(proof):
    old = common.read(p.E / 'report.json')
    routes = common.read(HERE / 'routes.json')
    before = set(old['atlas']['targets'])
    assert routes['root'] == old['target'] == signed.TARGET
    assert routes['closureDigest'] == old['closureDigest']
    assert routes['count'] == len(before) == 834
    assert set(old['paths']) == set(WATCH[:-2]) and len(old['paths']) == 53
    assert old['excluded'] == signed.exclude()
    cuts = {}
    for site, entry, count in [('AxisResonance.pulse', MIRROR, 92), ('AxisPrice.laws', CROSSING, 74)]:
        cut = routes['cuts']['FieldTarget.' + site]
        modules = cut['modules']
        assert len(modules) == cut['onlyThrough'] and set(modules) <= before
        assert Counter(v[0] for v in modules.values() if len(v) == 1) == cut['entries']
        cuts[entry] = sorted(m for m, v in modules.items() if v == [entry])
        assert len(cuts[entry]) == count
    missing = set(cuts[MIRROR]) | set(cuts[CROSSING])
    assert len(missing) == 166 and proof == before - missing
    return cuts


def build_record(work):
    for name in ['AxisInterfaces.lean', 'InterfacePaths.lean']:
        assert inputs.read(work / name) == inputs.read(HERE / name)
    return dict(object=digest(work / 'AxisInterfaces.olean'), log=inputs.read(work / 'build.log'),
                replay=inputs.read(work / 'replay.log').strip(), trace=inputs.read(work / 'trace.log').strip())


def check_build(row, files):
    assert inputs.digest.fullmatch(row['object'])
    assert row['replay'] == 'KERNEL_REPLAY ' + ROOT
    assert row['trace'] == 'CHECKED_GRAPH ' + TARGET + ' 158684'
    assert inputs.check_reports(ROOT, files[ROOT], row['log']) == 26
    lines = row['log'].splitlines()
    assert len(lines) == 28
    assert lines[-3:-1] == [f'{TARGET} (nc : {NC})', f'  (mb : {MB}) : {RESULT}']
    assert lines[-1] == f"'{TARGET}' depends on axioms: [propext, Classical.choice, Quot.sound]"


def expected_objects(row, r):
    objects = common.read(common.E / 'selected-build.json')['objects']
    for folder in [signed.E, p.E]:
        objects.update({n: b['object'] for n, b in common.read(folder / 'build.json').items()})
    objects[ROOT] = row['object']
    return {n: objects[n] for n in r['objects']}


if __name__ == '__main__':
    records.main(sys.modules[__name__])
