"""Verify the all-field proof using a single sequence of finite polynomials."""
from pathlib import Path
import sys

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / 'recovery'))
import verify_recovery as prev
from verify_recovery import common, inputs, p, records, signed, TRANS, F

E = HERE / 'evidence'
LABEL = 'axisGrid'
DRIVER = 'FiniteGridPaths.lean'
GRAPH = 'grid-graph.ndjson'
ROOT = 'FiniteGridERH'
TARGET = 'FieldTarget.FiniteGrid.supplied_erh'
TYPE = prev.TYPE
NEW = ['FiniteGridBound', 'FiniteGridError', 'FiniteGridLimit', ROOT]
REPLACED = prev.REPLACED
DECLS, MODULES, PROOF = 164731, 5491, 761
S = F + 'FiniteGrid.'
O = F + 'Recovery.'
EXTERNAL_PATHS = prev.EXTERNAL_PATHS
AUX = 'OAI.NumberTheory.Transcendence.MatrixApprox.Defs'
BOUND = 'OAI.NumberTheory.Transcendence.Grid.small_vandermonde_inv'
REQUIRED = (prev.REQUIRED | {S + x for x in (
    'Line', 'field', 'limit', 'approximation', 'poly', 'loss', 'budget', 'entry', 'height', 'stage', 'error')})
EXCLUDE = sorted(set(prev.EXCLUDE) | {prev.TARGET, O + 'supplied_line', O + 'conclusion',
                                      S + 'equivalence', S + 'tends'})
WATCH = ([x for x in prev.WATCH if x not in EXCLUDE] + [BOUND] +
         [S + x for x in ('separation', 'tame', 'inverse_entry', 'budget_nonneg', 'error_nonneg',
                          'local_error', 'coefficient_error', 'polynomial_error', 'loss_zero',
                          'exists_stage', 'stage_spec', 'disk', 'convergence', 'limit_eq', 'field_eq',
                          'two_limits', 'zeros', 'supplied_line', 'conclusion')])


def sources(upstream=None, recipe=None):
    prior, files, parent = prev.sources(upstream, recipe)
    assert parent == common.read(prev.E / 'manifest.json')
    g = common.read(common.E / 'imports.json')
    g.update({n: s['imports'] for n, s in common.read(common.E / 'sources.json')['selected'].items()})
    for base in (signed.E, p.E, prev.prev.prev.prev.prev.prev.prev.E, prev.prev.prev.prev.prev.prev.E, prev.prev.prev.prev.prev.E, prev.prev.prev.prev.E, prev.prev.prev.E, prev.prev.E, prev.E):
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
    assert len(order) == 993 and len(common.upstream(names)) == 798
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
    assert AUX not in before and proof == before | {AUX}
    cuts = prev.removed(before)
    return dict(added=[AUX], dropped=[], retainedMirror=cuts['retainedMirror'],
                retainedCrossing=cuts['retainedCrossing'])


def shared_paths(path):
    """Find two paths of direct theorem-body edges to the very same interpolation identity."""
    from collections import deque
    import json
    with path.open(encoding='utf8') as f:
        next(f)
        next(f)
        names, _, kinds, _, bodies = zip(*(json.loads(line) for line in f))
    index = {n: i for i, n in enumerate(names)}

    def shortest(src, dst):
        start, stop = index[src], index[dst]
        parent, todo = {start: -1}, deque([start])
        while todo and stop not in parent:
            i = todo.popleft()
            for j in bodies[i]:
                if j not in parent:
                    parent[j] = i
                    todo.append(j)
        assert stop in parent, (src, dst)
        trace, i = [], stop
        while i != -1:
            assert kinds[i] == 'theorem'
            trace.append(names[i])
            i = parent[i]
        return trace[::-1]

    trails = {}
    for key, steps in VIA.items():
        trail = [TARGET]
        for dst in steps:
            trail.extend(shortest(trail[-1], dst)[1:])
        trails[key] = trail
    return trails


GRID = 'OAI.NumberTheory.Transcendence.Grid.'
INTERPOLATION = GRID + 'vander_mul_lagrange_of_le'
VIA = {
    'price': [O + 'control_of_matrix', F + 'AxisCollision.wins',
              'OAI.NumberTheory.ExtendedRiemannHypothesis.Marginal.WittPacking.interpolation',
              GRID + 'eval_mvL_grid', INTERPOLATION],
    'samples': [S + 'two_limits', S + 'coefficient_error', S + 'inverse_entry',
                BOUND, GRID + 'vandermonde_inv_eq_lagrange', INTERPOLATION],
}


def build_record(work):
    assert inputs.read(work / DRIVER) == inputs.read(HERE / DRIVER)
    _, files, _ = sources()
    rows = signed.report_build(work, files, set(NEW))
    return dict(object=rows[ROOT]['object'], builds=rows, shared=shared_paths(work / GRAPH),
                trace=inputs.read(work / 'grid-graph.log').strip())


def check_build(row, files):
    rows = row['builds']
    assert set(rows) == set(NEW) and rows[ROOT]['object'] == row['object']
    assert row['trace'] == f'CHECKED_GRAPH {TARGET} {DECLS}'
    assert rows[ROOT]['log'].splitlines()[0] == f'{TARGET} : {TYPE}'
    for n, b in rows.items():
        assert inputs.digest.fullmatch(b['object']) and b['replay'] == 'KERNEL_REPLAY ' + n
        reports = inputs.check_reports(n, files[n], b['log'])
        assert reports > 0 and b['axiomAudit'] == f'AXIOM_ALLOWLIST_PASS {reports}'
    assert set(row['shared']) == set(VIA)
    for name, steps in VIA.items():
        trail = row['shared'][name]
        assert trail[0] == TARGET and trail[-1] == INTERPOLATION
        assert [n for n in trail if n in steps] == steps
        assert not set(EXCLUDE).intersection(trail)
    print('GRID_BUILD_PASS', len(rows), 'module replays')


def expected_objects(row, r):
    objects = common.read(common.E / 'selected-build.json')['objects']
    for folder in [signed.E, p.E]:
        objects.update({n: b['object'] for n, b in common.read(folder / 'build.json').items()})
    for folder in [prev.prev.prev.prev.prev.prev.prev.E, prev.prev.prev.prev.prev.prev.E, prev.prev.prev.prev.prev.E, prev.prev.prev.prev.E, prev.prev.prev.E, prev.prev.E, prev.E]:
        objects.update({n: b['object'] for n, b in common.read(folder / 'build.json')['builds'].items()})
    objects.update({n: b['object'] for n, b in row['builds'].items()})
    return {n: objects[n] for n in r['objects']}


if __name__ == '__main__':
    records.main(sys.modules[__name__])

    # Also check the two branches when comparing a separately built graph.
    import argparse
    flags = argparse.ArgumentParser(add_help=False)
    flags.add_argument('--graph', type=Path)
    flags.add_argument('--build', action='store_true')
    flags.add_argument('--prepare', type=Path)
    args, _ = flags.parse_known_args()
    for path in [args.graph, args.prepare / 'audit' / GRAPH if args.build else None]:
        if path is not None:
            for key, steps in shared_paths(path).items():
                print('GRID_SHARED_PATH', key, ' -> '.join(steps))
