"""Verify the all-field proof from joint Taylor and cylinder matrices."""
from pathlib import Path
import sys

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / 'prefix'))
import verify_prefix as prev
from verify_prefix import common, inputs, p, records, signed, TRANS, F

E = HERE / 'evidence'
LABEL = 'axisRecovery'
DRIVER = 'RecoveryPaths.lean'
GRAPH = 'recovery-graph.ndjson'
ROOT = 'RecoveryERH'
TARGET = 'FieldTarget.Recovery.supplied_erh'
TYPE = prev.TYPE
NEW = ['RecoveryMatrix', 'RecoveryLimit', 'RecoverySeries', 'RecoveryJoint', 'RecoveryPacket',
       'RecoveryPrice', 'RecoveryChannel', 'RecoveryTower', ROOT]
REPLACED = prev.REPLACED | {prev.ROOT, 'SeriesTower', 'SeriesChannel'}
DECLS, MODULES, PROOF = 164658, 5486, 760
OLD = F + 'Series.'
P = F + 'Prefix.'
S = F + 'Recovery.'
J = S + 'Joint.'
R = F + 'RecoveryPrice.'
EXTERNAL_PATHS = prev.EXTERNAL_PATHS
RETIRED = {OLD + x for x in ('Line', 'Fits', 'restored', 'quotient', 'selected')} | {P + 'Line'}
KEPT = {OLD + x for x in ('entire', 'on_strip', 'calibrate')}
REQUIRED = ((prev.REQUIRED - RETIRED) |
            {S + x for x in ('Line', 'quotient', 'restored', 'reading', 'recover', 'extract',
                             'node', 'table', 'data', 'coefficient', 'side', 'packet', 'readAt',
                             'topSlot', 'baseSlot', 'taylor', 'sectionSum')} |
            {J + x for x in ('readerOf', 'channel', 'column', 'unit', 'crossing')} |
            {R + x for x in ('size', 'splitCode', 'splitIndex', 'Fit', 'Obstruction')})
EXCLUDE = sorted(set(prev.EXCLUDE) | RETIRED | {
    prev.TARGET, S + 'equivalence', R + 'equivalence', S + 'supplied_reading',
    P + 'supplied_line', P + 'conclusion', P + 'control_of_matrix', P + 'matrix_obstruction',
    P + 'iff_series'} | {x for x in prev.WATCH if x.startswith(OLD) and x not in KEPT})
WATCH = ([x for x in prev.WATCH if x not in EXCLUDE] +
         [R + x for x in ('split_injective', 'join', 'forget', 'transfer')] +
         [J + x for x in ('factor', 'resolve', 'pair', 'compose', 'trace_unit', 'crossing_eq')] +
         [S + x for x in (
             'supplied_line', 'conclusion', 'line', 'strip', 'upper', 'checks', 'lower', 'rational',
             'root_clear', 'lift_layer', 'lift_of_exact', 'control_of_matrix', 'matrix_obstruction',
             'turn_formula', 'turn_reading', 'relative_order', 'layer_reading', 'restore',
             'order_rational', 'rational_reading', 'quotient_eq', 'spec', 'identify', 'reading_eq',
             'reading_zero', 'top_read', 'base_read', 'top_side', 'base_side', 'distinct',
             'reconstruct', 'reconstruction', 'coefficient_eq', 'convergence', 'residual',
             'expansion', 'summable_taylor', 'remainder', 'difference', 'exact_row', 'evaluate',
             'shift', 'inverse', 'node_injective')])


def sources(upstream=None, recipe=None):
    prior, files, parent = prev.sources(upstream, recipe)
    assert parent == common.read(prev.E / 'manifest.json')
    g = common.read(common.E / 'imports.json')
    g.update({n: s['imports'] for n, s in common.read(common.E / 'sources.json')['selected'].items()})
    for base in (signed.E, p.E, prev.prev.prev.prev.prev.prev.E, prev.prev.prev.prev.prev.E, prev.prev.prev.prev.E, prev.prev.prev.E, prev.prev.E, prev.E):
        g.update(common.read(base / 'manifest.json')['imports'])
    assert set(f.stem for f in HERE.glob('*.lean')) == set(NEW) | {Path(DRIVER).stem}
    for n in NEW:
        files[n] = inputs.read(HERE / (n + '.lean'))
        g[n] = inputs.imports(files[n])
    names = common.reachable(g, ROOT)
    assert names - set(prior) == set(NEW)
    assert set(prior) - names == REPLACED - prev.REPLACED, sorted(set(prior) - names)
    order = [n for n in prior if n in names] + NEW
    done = set()
    for n in order:
        assert set(g[n]).intersection(names) <= done, n
        done.add(n)
    assert common.upstream(prior) == common.upstream(names)
    assert len(order) == 989 and len(common.upstream(names)) == 798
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
                trace=inputs.read(work / 'recovery-graph.log').strip())


def check_build(row, files):
    rows = row['builds']
    assert set(rows) == set(NEW) and rows[ROOT]['object'] == row['object']
    assert row['trace'] == f'CHECKED_GRAPH {TARGET} {DECLS}'
    assert rows[ROOT]['log'].splitlines()[0] == f'{TARGET} : {TYPE}'
    for n, b in rows.items():
        assert inputs.digest.fullmatch(b['object']) and b['replay'] == 'KERNEL_REPLAY ' + n
        reports = inputs.check_reports(n, files[n], b['log'])
        assert reports > 0 and b['axiomAudit'] == f'AXIOM_ALLOWLIST_PASS {reports}'
    print('RECOVERY_BUILD_PASS', len(rows), 'module replays')


def expected_objects(row, r):
    objects = common.read(common.E / 'selected-build.json')['objects']
    for folder in [signed.E, p.E]:
        objects.update({n: b['object'] for n, b in common.read(folder / 'build.json').items()})
    for folder in [prev.prev.prev.prev.prev.prev.E, prev.prev.prev.prev.prev.E, prev.prev.prev.prev.E, prev.prev.prev.E, prev.prev.E, prev.E]:
        objects.update({n: b['object'] for n, b in common.read(folder / 'build.json')['builds'].items()})
    objects.update({n: b['object'] for n, b in row['builds'].items()})
    return {n: objects[n] for n in r['objects']}


if __name__ == '__main__':
    records.main(sys.modules[__name__])
