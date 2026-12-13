"""Check the mask-residue construction and its use in all-field ERH."""
from pathlib import Path
import re
import sys

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / 'strip'))
import verify_strip as prev
from verify_strip import common, inputs, iv, p, records, signed

E = HERE / 'evidence'
LABEL = 'axisSquare'
DRIVER = 'SquarePaths.lean'
GRAPH = 'square-graph.ndjson'
ROOT = 'AxisSquareERH'
TARGET = 'FieldTarget.AxisSquare.supplied_erh'
TYPE = iv.RESULT
REPLACED = iv.REPLACED | {iv.ROOT, prev.ROOT}
REQUIRED = iv.REQUIRED
DECLS, MODULES, PROOF = 163527, 5441, 763
NEW = ['AxisMesh', 'AxisTables', 'AxisLocalPrice', 'AxisSquareProof', ROOT]
TRANS = 'OAI.NumberTheory.Transcendence.'
EXCLUDE = sorted(set(prev.EXCLUDE) | {prev.TARGET, prev.TARGET.replace('supplied_erh', 'noCrossing')}
                 | {TRANS + name for name in (
    'Tensor.RobustPrice.assemblyStep', 'Tensor.WireGeometry.MetricResults.assemblyStep',
    'Schanuel.TensorPrice.of_estimates', 'Tensor.Tropical.assemblyStepBlock',
    'Tensor.Dual.mesh_separate', 'Tensor.Dual.mesh_separate_restricted')})
WATCH = ([n.replace('AxisStrip.', 'AxisSquare.') for n in prev.WATCH] +
         ['FieldTarget.' + name for name in (
             'AxisMesh.residues', 'AxisMesh.transference', 'AxisMesh.dyadic',
             'AxisTables.mask_prod', 'AxisTables.word_mask', 'AxisTables.binary',
             'AxisTables.tables', 'AxisTables.column_bound', 'AxisTables.scale_contract',
             'AxisTables.small', 'AxisLocalPrice.rational_test', 'AxisLocalPrice.direct',
             'AxisLocalPrice.nonTree', 'AxisLocalPrice.plane', 'AxisLocalPrice.laws')] +
         [TRANS + name for name in (
             'Arith.TransferLaws.assemblyStep', 'Tensor.Diagonal.NoCrossing.impossible',
             'Schanuel.TensorPrice.AsymptoticOrder.of_prices',
             'Schanuel.TensorPrice.AsymptoticSpan.mask')])


def direct(s):
    """Reuse the field argument byte-for-byte from the end of the price namespace."""
    s = 'import AxisLocalPrice\n' + s
    s, removed = re.subn(r'(?m)^import OAI\.NumberTheory\.Transcendence\.'
                         r'(?:Arith\.Geometry\.Transference|Schanuel\.TensorPrice\.Square|'
                         r'Tensor\.Robust\.Final|Tensor\.Tropical\.Crossing|'
                         r'Tensor\.WireGeometry\.(?:Crossing|Kirsz))\n', '', s)
    assert removed == 6
    start = s.index('/-!\n# Isolating')
    stop = s.index('end FieldTarget.AxisPrice')
    return s[:start] + """/-!
# The signed criterion with direct rational prices

Generated from AxisInterfaces.lean, replacing the price construction with
the rational mask and common-residue argument in AxisLocalPrice.
The remaining interface and its source attribution are unchanged.
-/

namespace FieldTarget.AxisPrice

open OAI.NumberTheory.Transcendence Tensor Diagonal Schanuel

theorem laws (nc : NoCrossing) : TensorPrice.Laws :=
  AxisLocalPrice.laws nc

""" + s[stop:]


def sources(upstream=None, recipe=None):
    prior, files, parent = prev.sources(upstream, recipe)
    assert parent == common.read(prev.E / 'manifest.json')
    g = common.read(common.E / 'imports.json')
    g.update({n: s['imports'] for n, s in common.read(common.E / 'sources.json')['selected'].items()})
    for base in (signed.E, p.E, prev.E):
        g.update(common.read(base / 'manifest.json')['imports'])
    assert set(f.stem for f in HERE.glob('*.lean')) == set(NEW) - {'AxisSquareProof'} | {Path(DRIVER).stem}
    for n in NEW:
        files[n] = direct(files[iv.ROOT]) if n == 'AxisSquareProof' else inputs.read(HERE / (n + '.lean'))
        g[n] = inputs.imports(files[n])
    names = common.reachable(g, ROOT)
    assert names - set(prior) == set(NEW)
    assert set(prior) - names - common.upstream(prior) == {iv.ROOT, prev.ROOT}
    order = [n for n in prior if n in names] + NEW
    done = set()
    for n in order:
        assert set(g[n]).intersection(names) <= done, n
        done.add(n)
    dropped = common.upstream(prior) - names
    assert len(dropped) == 15 and len(common.upstream(names)) == 804
    assert {n for n in names if n.startswith(TRANS + 'Tensor.Robust.')} == {TRANS + 'Tensor.Robust.Spec'}
    manifest = dict(root=ROOT, target=TARGET, imported=len(order),
                    imports={n: g[n] for n in NEW},
                    upstreamImports=len(common.upstream(order)), replaced=sorted(REPLACED),
                    removedImports=sorted(dropped), parent=common.text_hash(prev.E / 'manifest.json'),
                    parentReport=common.text_hash(prev.E / 'report.json'),
                    sources={n: inputs.sha(files[n]) for n in NEW},
                    driver=common.text_hash(HERE / DRIVER))
    return order, files, manifest


def removed(proof):
    old = common.read(prev.E / 'report.json')
    before = set(old['atlas']['targets'])
    cuts = prev.removed(before)
    missing = before - proof
    assert proof <= before and len(missing) == 18
    assert all(set(cuts[k]) <= proof for k in ('retainedMirror', 'retainedCrossing'))
    assert sum(m.startswith(TRANS + 'Tensor.Robust.') for m in missing) == 10
    assert {m.removeprefix(TRANS) for m in proof if m.startswith((TRANS + 'Tensor.Tropical.', TRANS + 'Tensor.Robust.'))} == {
        'Tensor.Robust.Spec', 'Tensor.Tropical.Laws', 'Tensor.Tropical.Separation'}
    return dict(dropped=sorted(missing), retainedMirror=cuts['retainedMirror'],
                retainedCrossing=cuts['retainedCrossing'])


def build_record(work):
    assert inputs.read(work / DRIVER) == inputs.read(HERE / DRIVER)
    files = {n: inputs.read(HERE / (n + '.lean')) for n in NEW if n != 'AxisSquareProof'}
    files['AxisSquareProof'] = direct(inputs.read(iv.HERE / (iv.ROOT + '.lean')))
    rows = signed.report_build(work, files, set(NEW))
    return dict(object=rows[ROOT]['object'], builds=rows,
                trace=inputs.read(work / 'square-graph.log').strip())


def check_build(row, files):
    rows = row['builds']
    assert set(rows) == set(NEW) and rows[ROOT]['object'] == row['object']
    assert row['trace'] == f'CHECKED_GRAPH {TARGET} {DECLS}'
    assert rows[ROOT]['log'].splitlines()[0] == f'{TARGET} : {TYPE}'
    for n, b in rows.items():
        assert inputs.digest.fullmatch(b['object']) and b['replay'] == 'KERNEL_REPLAY ' + n
        reports = inputs.check_reports(n, files[n], b['log'])
        assert reports > 0 and b['axiomAudit'] == f'AXIOM_ALLOWLIST_PASS {reports}'
    print('SQUARE_BUILD_PASS', len(rows), 'module replays')


def expected_objects(row, r):
    objects = common.read(common.E / 'selected-build.json')['objects']
    for folder in [signed.E, p.E]:
        objects.update({n: b['object'] for n, b in common.read(folder / 'build.json').items()})
    objects.update({n: b['object'] for n, b in common.read(prev.E / 'build.json')['builds'].items()})
    objects.update({n: b['object'] for n, b in row['builds'].items()})
    return {n: objects[n] for n in r['objects']}


if __name__ == '__main__':
    records.main(sys.modules[__name__])
