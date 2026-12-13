"""Verify the corrected-root, relative-quotient and matrix crossing proof."""
from pathlib import Path
import sys

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
import verify_phase as prev
from verify_phase import common, inputs, p, records, signed, TRANS

E = HERE / 'evidence'
LABEL = 'axisRooted'
DRIVER = 'RootedPaths.lean'
GRAPH = 'rooted-graph.ndjson'
ROOT = 'RootedERH'
TARGET = 'FieldTarget.Rooted.supplied_erh'
TYPE = prev.TYPE
NEW = ['RootedOrders', 'RootedChannel', 'RootedTower', 'CylinderWire', 'CylinderShop',
       'RootedPrice', 'RootedComparison', ROOT]
REPLACED = prev.REPLACED | {prev.ROOT, 'AxisSquareProof', 'AxisLocalPrice'}
DECLS, MODULES, PROOF = 163545, 5447, 760
F = 'FieldTarget.'
DIAG = TRANS + 'Tensor.Diagonal.'
OLD = F + 'PrimePairs.AxisSparse.'
REQUIRED = (prev.REQUIRED - {DIAG + 'NoCrossing'}) | {
    F + 'RootedPrice.Fit', F + 'RootedPrice.Obstruction', F + 'Rooted.Quarter',
    F + 'Rooted.quotient', F + 'Rooted.roots', F + 'Rooted.Reading'}
SKIP = (F + 'AxisBudget.', F + 'AxisSigned.', F + 'AxisLocalPrice.',
        F + 'AxisPhase.', DIAG + 'NoCrossing.')
EXCLUDE = sorted(set(prev.EXCLUDE) | {prev.TARGET, DIAG + 'diagonal_impossible',
                 DIAG + 'NoCrossing', F + 'RootedPrice.obstruction',
                 F + 'Rooted.root_series', F + 'Rooted.equivalence', F + 'Rooted.supplied_contact'} |
                 {x for x in prev.WATCH if x.startswith(SKIP)} |
                 {OLD + x for x in ('rational', 'checks', 'lower', 'lift_of_exact', 'lift_layer',
                                    'upper', 'strip', 'single', 'conclusion')})
WATCH = ([x for x in prev.WATCH if x not in EXCLUDE] +
         [F + 'Rooted.' + x for x in (
             'supplied_quarter', 'conclusion', 'quarter', 'field_zero', 'strip', 'upper', 'checks',
             'lower', 'rational', 'root_clear', 'lift_layer', 'lift_of_exact',
             'control_of_matrix', 'matrix_obstruction', 'rational_value', 'order_roots',
             'order_field', 'relative_order', 'pull', 'push', 'layer_reading', 'rational_reading',
             'turn_reading', 'turn_formula', 'force', 'single')] +
         [F + 'CylinderWire.' + x for x in (
             'pair', 'read_word', 'compose', 'trace_unit', 'crossing_eq', 'encode_injective', 'binary')] +
         [F + 'CylinderShop.around'] +
         [F + 'RootedPrice.' + x for x in (
             'local_rule', 'rational_test', 'direct', 'cannot_buy', 'nonTree', 'plane', 'laws')] +
         [DIAG + x for x in (
             'CrossingImpliesPatch.assemblyStep', 'PatchImpliesCompression.assemblyStep',
             'Host.assemblyStep', 'CompressionImpliesPhaseA.assemblyStep',
             'Recut.assemblyStep', 'Near.diag')])


def comparison(s):
    before = s[:s.index("#print axioms FieldTarget.AxisCollision.wins")] + "#print axioms FieldTarget.AxisCollision.wins\n"
    after = s[s.rindex("/-!", 0, s.index("namespace FieldTarget.AxisCofinal")):s.index("#print axioms FieldTarget.AxisCofinal.control")]
    result = before + "\n" + after + "#print axioms FieldTarget.AxisCofinal.control\n"
    result = result.replace("AxisLocalPrice", "RootedPrice").replace(
        "OAI.NumberTheory.Transcendence.Tensor.Diagonal.NoCrossing", "RootedPrice.Obstruction"
    ).replace("(nc : NoCrossing)", "(nc : RootedPrice.Obstruction)")
    result = result.replace("The signed criterion with direct rational prices", "The cylinder crossing obstruction supplies the cofinal comparison")
    return result.replace("Generated from AxisInterfaces.lean", "Specialized from AxisSquareProof.lean")


def sources(upstream=None, recipe=None):
    prior, files, parent = prev.sources(upstream, recipe)
    assert parent == common.read(prev.E / 'manifest.json')
    g = common.read(common.E / 'imports.json')
    g.update({n: s['imports'] for n, s in common.read(common.E / 'sources.json')['selected'].items()})
    for base in (signed.E, p.E, prev.prev.prev.E, prev.prev.E, prev.E):
        g.update(common.read(base / 'manifest.json')['imports'])
    assert set(f.stem for f in HERE.glob('*.lean')) == set(NEW) - {'RootedComparison'} | {Path(DRIVER).stem}
    for n in NEW:
        files[n] = (comparison(files['AxisSquareProof']) if n == 'RootedComparison'
                    else inputs.read(HERE / (n + '.lean')))
        g[n] = inputs.imports(files[n])
    names = common.reachable(g, ROOT)
    assert names - set(prior) == set(NEW)
    assert set(prior) - names == REPLACED - prev.REPLACED
    order = [n for n in prior if n in names] + NEW
    done = set()
    for n in order:
        assert set(g[n]).intersection(names) <= done, n
        done.add(n)
    assert common.upstream(prior) == common.upstream(names)
    assert len(order) == 978 and len(common.upstream(names)) == 798
    manifest = dict(root=ROOT, target=TARGET, imported=len(order),
                    imports={n: g[n] for n in NEW},
                    upstreamImports=len(common.upstream(order)), replaced=sorted(REPLACED),
                    removedImports=[], parent=common.text_hash(prev.E / 'manifest.json'),
                    parentReport=common.text_hash(prev.E / 'report.json'),
                    sources={n: inputs.sha(files[n]) for n in NEW},
                    driver=common.text_hash(HERE / DRIVER))
    return order, files, manifest


def removed(proof):
    before = set(common.read(prev.E / 'report.json')['atlas']['targets'])
    assert proof == before
    cuts = prev.removed(before)
    return dict(dropped=[], retainedMirror=cuts['retainedMirror'],
                retainedCrossing=cuts['retainedCrossing'])


def build_record(work):
    assert inputs.read(work / DRIVER) == inputs.read(HERE / DRIVER)
    _, files, _ = sources()
    rows = signed.report_build(work, files, set(NEW))
    return dict(object=rows[ROOT]['object'], builds=rows,
                trace=inputs.read(work / 'rooted-graph.log').strip())


def check_build(row, files):
    rows = row['builds']
    assert set(rows) == set(NEW) and rows[ROOT]['object'] == row['object']
    assert row['trace'] == f'CHECKED_GRAPH {TARGET} {DECLS}'
    assert rows[ROOT]['log'].splitlines()[0] == f'{TARGET} : {TYPE}'
    for n, b in rows.items():
        assert inputs.digest.fullmatch(b['object']) and b['replay'] == 'KERNEL_REPLAY ' + n
        reports = inputs.check_reports(n, files[n], b['log'])
        assert reports > 0 and b['axiomAudit'] == f'AXIOM_ALLOWLIST_PASS {reports}'
    print('ROOTED_BUILD_PASS', len(rows), 'module replays')


def expected_objects(row, r):
    objects = common.read(common.E / 'selected-build.json')['objects']
    for folder in [signed.E, p.E]:
        objects.update({n: b['object'] for n, b in common.read(folder / 'build.json').items()})
    for folder in [prev.prev.prev.E, prev.prev.E, prev.E]:
        objects.update({n: b['object'] for n, b in common.read(folder / 'build.json')['builds'].items()})
    objects.update({n: b['object'] for n, b in row['builds'].items()})
    return {n: objects[n] for n in r['objects']}


if __name__ == '__main__':
    records.main(sys.modules[__name__])
