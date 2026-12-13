"""Verify the all-field proof from finite root and ideal prefixes."""
from pathlib import Path
import sys

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / 'series'))
import verify_series as prev
from verify_series import common, inputs, p, records, signed, TRANS, F

E = HERE / 'evidence'
LABEL = 'axisPrefix'
DRIVER = 'PrefixPaths.lean'
GRAPH = 'prefix-graph.ndjson'
ROOT = 'PrefixERH'
TARGET = 'FieldTarget.Prefix.supplied_erh'
TYPE = prev.TYPE
NEW = ['PrefixRate', 'PrefixCut', 'PrefixLimit', ROOT]
REPLACED = prev.REPLACED | {prev.ROOT}
DECLS, MODULES, PROOF = 164592, 5480, 760
OLD = F + 'Series.'
S = F + 'Prefix.'
EXTERNAL_PATHS = prev.EXTERNAL_PATHS
REQUIRED = prev.REQUIRED | {S + x for x in (
    'Line', 'Matches', 'value', 'roots', 'ideals', 'power', 'left', 'right',
    'weight', 'coeff', 'x', 'point', 'rate', 'width', 'Approx')}
EXCLUDE = sorted(set(prev.EXCLUDE) | {
    prev.TARGET, OLD + 'supplied_line', OLD + 'control_of_matrix',
    OLD + 'matrix_obstruction', S + 'equivalence', S + 'unique'})
WATCH = ([x for x in prev.WATCH if x not in EXCLUDE] + [S + x for x in (
    'supplied_line', 'conclusion', 'control_of_matrix', 'matrix_obstruction',
    'iff_series', 'precision', 'bound', 'rigidity', 'distance', 'x_one',
    'Approx.mul', 'Approx.pow', 'Approx.inv', 'Approx.finite_limit', 'Approx.exact_values',
    'discount', 'tail', 'rate_zero', 'rate_pos', 'strip', 'ideal_sum', 'ideal_approx',
    'ideal_term', 'doubled', 'weights', 'weight_nonneg', 'root_approx', 'root_sum',
    'root_bound', 'root_term')])


def sources(upstream=None, recipe=None):
    prior, files, parent = prev.sources(upstream, recipe)
    assert parent == common.read(prev.E / 'manifest.json')
    g = common.read(common.E / 'imports.json')
    g.update({n: s['imports'] for n, s in common.read(common.E / 'sources.json')['selected'].items()})
    for base in (signed.E, p.E, prev.prev.prev.prev.prev.E, prev.prev.prev.prev.E, prev.prev.prev.E, prev.prev.E, prev.E):
        g.update(common.read(base / 'manifest.json')['imports'])
    assert set(f.stem for f in HERE.glob('*.lean')) == set(NEW) | {Path(DRIVER).stem}
    for n in NEW:
        files[n] = inputs.read(HERE / (n + '.lean'))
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
    assert len(order) == 983 and len(common.upstream(names)) == 798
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
                trace=inputs.read(work / 'prefix-graph.log').strip())


def check_build(row, files):
    rows = row['builds']
    assert set(rows) == set(NEW) and rows[ROOT]['object'] == row['object']
    assert row['trace'] == f'CHECKED_GRAPH {TARGET} {DECLS}'
    assert rows[ROOT]['log'].splitlines()[0] == f'{TARGET} : {TYPE}'
    for n, b in rows.items():
        assert inputs.digest.fullmatch(b['object']) and b['replay'] == 'KERNEL_REPLAY ' + n
        reports = inputs.check_reports(n, files[n], b['log'])
        assert reports > 0 and b['axiomAudit'] == f'AXIOM_ALLOWLIST_PASS {reports}'
    print('PREFIX_BUILD_PASS', len(rows), 'module replays')


def expected_objects(row, r):
    objects = common.read(common.E / 'selected-build.json')['objects']
    for folder in [signed.E, p.E]:
        objects.update({n: b['object'] for n, b in common.read(folder / 'build.json').items()})
    for folder in [prev.prev.prev.prev.prev.E, prev.prev.prev.prev.E, prev.prev.prev.E, prev.prev.E, prev.E]:
        objects.update({n: b['object'] for n, b in common.read(folder / 'build.json')['builds'].items()})
    objects.update({n: b['object'] for n, b in row['builds'].items()})
    return {n: objects[n] for n in r['objects']}


if __name__ == '__main__':
    records.main(sys.modules[__name__])
