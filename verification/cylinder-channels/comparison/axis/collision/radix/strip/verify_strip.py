"""Check the closed vertical-transport proof. See README.md for the rebuild command."""
from pathlib import Path
import sys

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / 'interfaces'))
import records
import verify_inputs as iv
from records import common, inputs, p, signed

E = HERE / 'evidence'
LABEL = 'axisStrip'
DRIVER = 'StripPaths.lean'
GRAPH = 'strip-graph.ndjson'
ROOT = 'AxisStripERH'
TARGET = 'FieldTarget.AxisStrip.supplied_erh'
TYPE = iv.RESULT
REPLACED = iv.REPLACED
REQUIRED = iv.REQUIRED
DECLS, MODULES, PROOF = 164587, 5457, 781
NEW = ['AxisTranslation', 'AxisMirror', ROOT]
BOOKS = 'OAI.LinearAlgebra.SpectralBooks.'
EXCLUDE = sorted(set(iv.EXCLUDE) | {signed.ERH + name for name in (
    'spectralPrice', 'TensorRate.flatLaw_of_jointConvexity', 'TensorRate.patch_of_flatLaw',
    'Reflection.Mirror.mirrorBound_of', 'Reflection.Mirror.widLaw_of_rates',
    'Reflection.Mirror.mixed_le', 'Reflection.Mirror.WidthLaw.flat', 'Reflection.Mirror.Twist.statement',
    'Reflection.Mirror.Capacity.controlledVectors')})
WATCH = iv.WATCH + ['FieldTarget.' + name for name in (
    'AxisSigned.of_mirror_noCrossing', 'AxisTranslation.star', 'AxisTranslation.transport',
    'AxisTranslation.slide', 'AxisTranslation.across', 'AxisMirror.calibrated',
    'AxisMirror.width_inc', 'AxisMirror.controlledVectors', 'AxisMirror.wire_price',
    'AxisMirror.measured_mixed', 'AxisMirror.mirror_limit', 'AxisMirror.mirror',
    'AxisStrip.of_noCrossing', 'AxisStrip.noCrossing')] + [
        'OAI.NumberTheory.Transcendence.Tensor.Diagonal.NoCrossing.assemblyStep',
        signed.ERH + 'TensorRate.priceHull', signed.ERH + 'Reflection.Mirror.strip_chart']


def sources(upstream=None, recipe=None):
    prior, files, parent = p.sources(upstream, recipe)
    assert parent == common.read(p.E / 'manifest.json')
    g = common.read(common.E / 'imports.json')
    g.update({n: s['imports'] for n, s in common.read(common.E / 'sources.json')['selected'].items()})
    g.update(common.read(signed.E / 'manifest.json')['imports'])
    g.update(parent['imports'])
    files[iv.ROOT] = inputs.read(iv.HERE / (iv.ROOT + '.lean'))
    inter = common.read(iv.E / 'manifest.json')
    assert inputs.sha(files[iv.ROOT]) == inter['sources'][iv.ROOT + '.lean']
    assert inter['parent'] == common.text_hash(p.E / 'manifest.json')
    assert set(f.stem for f in HERE.glob('*.lean')) == set(NEW) | {Path(DRIVER).stem}
    for n in NEW:
        files[n] = inputs.read(HERE / (n + '.lean'))
    additions = [iv.ROOT] + NEW
    for n in additions:
        g[n] = inputs.imports(files[n])
    names = common.reachable(g, ROOT)
    assert names - set(prior) == set(additions)
    assert set(prior) - names - common.upstream(prior) == REPLACED
    order = [n for n in prior if n in names] + additions
    done = set()
    for n in order:
        assert set(g[n]).intersection(names) <= done, n
        done.add(n)
    dropped = common.upstream(prior) - names
    assert len(dropped) == 49 and len(common.upstream(names)) == 819
    assert sum(n.startswith(BOOKS) for n in dropped) == 35
    assert not any(n.startswith(BOOKS) for n in names)
    manifest = dict(root=ROOT, target=TARGET, imported=len(order),
                    imports={n: g[n] for n in additions},
                    upstreamImports=len(common.upstream(order)), replaced=sorted(REPLACED),
                    removedImports=sorted(dropped), parent=common.text_hash(iv.E / 'manifest.json'),
                    parentReport=common.text_hash(p.E / 'report.json'),
                    sources={n: inputs.sha(files[n]) for n in additions},
                    driver=common.text_hash(HERE / DRIVER))
    return order, files, manifest


def removed(proof):
    old = common.read(p.E / 'report.json')
    base = common.read(iv.E / 'report.json')
    before = set(old['atlas']['targets'])
    cuts = iv.removed(set(base['atlas']['targets']))
    mirror = set(cuts[iv.MIRROR])
    crossing = set(cuts[iv.CROSSING])
    missing = before - proof
    assert proof <= before and crossing <= proof
    assert len(missing) == 53 and missing <= mirror
    assert sum(m.startswith(BOOKS) for m in missing) == 35
    assert not any(m.startswith(BOOKS) for m in proof)
    return dict(dropped=sorted(missing), retainedMirror=sorted(mirror & proof),
                retainedCrossing=sorted(crossing))


def build_record(work):
    assert inputs.read(work / DRIVER) == inputs.read(HERE / DRIVER)
    files = {n: inputs.read(HERE / (n + '.lean')) for n in NEW}
    rows = signed.report_build(work, files, set(NEW))
    return dict(object=rows[ROOT]['object'], builds=rows,
                trace=inputs.read(work / 'strip-graph.log').strip())


def check_build(row, files):
    rows = row['builds']
    assert set(rows) == set(NEW) and rows[ROOT]['object'] == row['object']
    assert row['trace'] == f'CHECKED_GRAPH {TARGET} {DECLS}'
    assert rows[ROOT]['log'].splitlines()[0] == f'{TARGET} : {TYPE}'
    for n, b in rows.items():
        assert inputs.digest.fullmatch(b['object']) and b['replay'] == 'KERNEL_REPLAY ' + n
        reports = inputs.check_reports(n, files[n], b['log'])
        assert reports > 0 and b['axiomAudit'] == f'AXIOM_ALLOWLIST_PASS {reports}'
    print('STRIP_BUILD_PASS', len(rows), 'module replays')


def expected_objects(row, r):
    objects = common.read(common.E / 'selected-build.json')['objects']
    for folder in [signed.E, p.E]:
        objects.update({n: b['object'] for n, b in common.read(folder / 'build.json').items()})
    objects[iv.ROOT] = common.read(iv.E / 'build.json')['object']
    objects.update({n: b['object'] for n, b in row['builds'].items()})
    return {n: objects[n] for n in r['objects']}


if __name__ == '__main__':
    records.main(sys.modules[__name__])
