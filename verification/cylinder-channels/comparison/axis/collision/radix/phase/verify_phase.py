"""Check the finite Fourier selection proof of the all-field statement."""
from pathlib import Path
import sys

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / 'square'))
import verify_square as prev
from verify_square import common, inputs, p, records, signed, TRANS

E = HERE / 'evidence'
LABEL = 'axisPhase'
DRIVER = 'PhasePaths.lean'
GRAPH = 'phase-graph.ndjson'
ROOT = 'AxisPhaseERH'
TARGET = 'FieldTarget.AxisPhase.supplied_erh'
TYPE = prev.TYPE
REPLACED = prev.REPLACED | {prev.ROOT, 'AxisMesh'}
REQUIRED = prev.REQUIRED
DECLS, MODULES, PROOF = 163444, 5438, 760
NEW = ['AxisFejer', 'AxisResidue', 'AxisPriceRadius', 'AxisPriceCold', 'AxisPriceRates',
       'AxisPricePatch', 'AxisTables', 'AxisLocalPrice', 'AxisSquareProof', ROOT]
CUT = {TRANS + n for n in ('Arith.Geometry.Transference', 'Arith.Geometry.Transfer',
                          'Tensor.Tropical.Laws')}
EXCLUDE = sorted(set(prev.EXCLUDE) | {prev.TARGET, TRANS + 'Arith.TransferLaws.assemblyStep',
                                     TRANS + 'Tensor.Tropical.finite_sites'} |
                 {n for n in prev.WATCH if n.startswith('FieldTarget.AxisMesh.')})
WATCH = ([n.replace('AxisSquare.', 'AxisPhase.') for n in prev.WATCH if n not in EXCLUDE] +
         ['FieldTarget.' + n for n in (
             'AxisFejer.chord', 'AxisFejer.cap', 'AxisFejer.gain', 'AxisFejer.layers',
             'AxisFejer.total', 'AxisFejer.select', 'AxisFejer.rounding',
             'AxisResidue.cancel', 'AxisResidue.positive', 'AxisResidue.simultaneous',
             'AxisResidue.dyadic')])


def revise(n, files):
    if n in ('AxisFejer', 'AxisResidue'):
        return inputs.read(HERE / (n + '.lean'))
    if n == 'AxisPriceRadius':
        s = files[n].replace('import OAI.NumberTheory.Transcendence.Tensor.Tropical.Laws\n', '')
        s = s.replace('and the support\nfactorization from Tensor/Tropical/Laws.lean.',
                      'with one optional site for the empty support.')
        return s.replace('  obtain ⟨I, _, _, s, f, _, back⟩ := Tropical.finite_sites _ S.finite_toSet',
                         """  classical
  let I := Option (↥S)
  let s : I → Plane := fun a => a.elim 0 Subtype.val
  let f : Plane → I := fun x => if h : x ∈ S then some ⟨x,h⟩ else none
  have back (x) (hx : x ∈ S) : s (f x) = x := by simp [s, f, hx]""")
    if n in ('AxisTables', 'AxisLocalPrice'):
        s = files[n].replace('A+15', 'A+9').replace('A+8', 'A+3')
        s = s.replace('import AxisMesh\n', 'import AxisResidue\n')
        return s.replace('AxisMesh.dyadic', 'AxisResidue.dyadic')
    if n == ROOT:
        s = files[prev.ROOT].replace('AxisSquare', 'AxisPhase').replace('import AxisPhaseProof', 'import AxisSquareProof')
        return s.replace('the vertical-transport mirror estimate', 'finite phase selection')
    return files[n]


def sources(upstream=None, recipe=None):
    prior, files, parent = prev.sources(upstream, recipe)
    assert parent == common.read(prev.E / 'manifest.json')
    g = common.read(common.E / 'imports.json')
    g.update({n: s['imports'] for n, s in common.read(common.E / 'sources.json')['selected'].items()})
    for base in (signed.E, p.E, prev.prev.E, prev.E):
        g.update(common.read(base / 'manifest.json')['imports'])
    assert set(f.stem for f in HERE.glob('*.lean')) == {'AxisFejer', 'AxisResidue', Path(DRIVER).stem}
    for n in NEW:
        files[n] = revise(n, files)
        g[n] = inputs.imports(files[n])
    names = common.reachable(g, ROOT)
    assert names - set(prior) == {'AxisFejer', 'AxisResidue', ROOT}
    assert set(prior) - names - common.upstream(prior) == {prev.ROOT, 'AxisMesh'}
    order = [n for n in prior if n in names and n not in NEW] + NEW
    done = set()
    for n in order:
        assert set(g[n]).intersection(names) <= done, n
        done.add(n)
    dropped = common.upstream(prior) - names
    assert dropped == CUT | {TRANS + 'Tensor.Tropical.' + n for n in ('Object', 'Simulation', 'Trajectory')}
    assert len(order) == 973 and len(common.upstream(names)) == 798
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
    assert proof == before - CUT
    assert all(set(cuts[k]) <= proof for k in ('retainedMirror', 'retainedCrossing'))
    return dict(dropped=sorted(CUT), retainedMirror=cuts['retainedMirror'],
                retainedCrossing=cuts['retainedCrossing'])


def build_record(work):
    assert inputs.read(work / DRIVER) == inputs.read(HERE / DRIVER)
    _, files, _ = sources()
    rows = signed.report_build(work, files, set(NEW))
    return dict(object=rows[ROOT]['object'], builds=rows,
                trace=inputs.read(work / 'phase-graph.log').strip())


def check_build(row, files):
    rows = row['builds']
    assert set(rows) == set(NEW) and rows[ROOT]['object'] == row['object']
    assert row['trace'] == f'CHECKED_GRAPH {TARGET} {DECLS}'
    assert rows[ROOT]['log'].splitlines()[0] == f'{TARGET} : {TYPE}'
    for n, b in rows.items():
        assert inputs.digest.fullmatch(b['object']) and b['replay'] == 'KERNEL_REPLAY ' + n
        reports = inputs.check_reports(n, files[n], b['log'])
        assert reports > 0 and b['axiomAudit'] == f'AXIOM_ALLOWLIST_PASS {reports}'
    print('PHASE_BUILD_PASS', len(rows), 'module replays')


def expected_objects(row, r):
    objects = common.read(common.E / 'selected-build.json')['objects']
    for folder in [signed.E, p.E]:
        objects.update({n: b['object'] for n, b in common.read(folder / 'build.json').items()})
    for folder in [prev.prev.E, prev.E]:
        objects.update({n: b['object'] for n, b in common.read(folder / 'build.json')['builds'].items()})
    objects.update({n: b['object'] for n, b in row['builds'].items()})
    return {n: objects[n] for n in r['objects']}


if __name__ == '__main__':
    records.main(sys.modules[__name__])
