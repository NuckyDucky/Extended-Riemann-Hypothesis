"""Verify the single-residue version of the signed cylinder proof."""
import argparse
from graphlib import TopologicalSorter
import json
from pathlib import Path
import sys

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
import check as signed
from check import inputs, common

E = HERE / 'evidence'
NEW = {'AxisRadix', 'AxisLedger'}
AFFECTED = NEW | {'OrbitContext', 'AxisCollision', 'AxisBudget', 'AxisCofinal', 'AxisSigned'}
DROP = {signed.ERH + 'DigitSum.' + n for n in ('Carry', 'Diagonal')}
WATCH = ['FieldTarget.' + n for n in (
    'AxisRadix.prefix_read', 'AxisRadix.packed_read', 'AxisRadix.separate',
    'AxisRadix.width', 'AxisRadix.saving', 'AxisRadix.close_bound',
    'AxisLedger.start', 'AxisLedger.exists_carry', 'OrbitContext.from_circuits',
    'OrbitContext.Block.realize')]


def packed(context):
    ns = signed.ERH + 'DigitSum'
    context = context.replace('import ' + ns + '.Diagonal', 'import AxisLedger')
    context = context.replace('import ' + ns + '.Carry\n', '')
    a = context.index('open private carryOverhead')
    b = context.index('noncomputable section', a)
    context = (context[:a] + 'open AxisLedger (carryOverhead carryWidth_nonneg Box Extended '
               'exists_carry Decomposition liftPart)\n\n' + context[b:])
    context = context.replace('(2 + 2 * Q.C + log 3 + log 2)', 'carryOverhead Q')
    return context.replace('attainable_initial fit hr', 'AxisLedger.start fit hr')


def sources(upstream=None, recipe=None):
    prior, files, parent = signed.sources(upstream, recipe)
    assert parent == common.read(signed.E / 'manifest.json')
    g = common.read(common.E / 'imports.json')
    g.update({n: s['imports'] for n, s in common.read(common.E / 'sources.json')['selected'].items()})
    g.update(parent['imports'])
    assert {p.stem for p in (HERE / 'source').glob('*.lean')} == NEW
    files.update({n: inputs.read(HERE / 'source' / (n + '.lean')) for n in NEW})
    files['OrbitContext'] = packed(files['OrbitContext'])
    for n in NEW | {'OrbitContext'}:
        g[n] = inputs.imports(files[n])
    names = common.reachable(g, signed.ROOT)
    assert set(prior) - names == DROP and names - set(prior) == NEW
    graph = {n: sorted(set(g[n]) & names) for n in sorted(names)}
    order = list(TopologicalSorter(graph).static_order())
    changed = set()
    for n in order:
        if n in NEW | {'OrbitContext'} or changed.intersection(graph[n]):
            changed.add(n)
    assert changed == AFFECTED
    m = dict(parent=common.text_hash(signed.E / 'manifest.json'), imported=len(names),
             upstreamImports=len(common.upstream(names)), removed=sorted(DROP),
             introduced=sorted(NEW), imports={n: g[n] for n in sorted(changed)},
             sources={n: inputs.sha(files[n]) for n in sorted(changed)})
    return order, files, m


def check_result(r, order):
    signed.check_report(r, order, WATCH)
    before = common.read(signed.E / 'report.json')
    def modules(t):
        return {m for s in t['split'].values() for m in s}
    assert modules(r) == modules(before) - DROP
    assert r['sufficientNames'] == before['sufficientNames']
    for route in r['paths'].values():
        assert not any(m in DROP for _, m in route)
    print('RADIX_PASS', len(common.upstream(order)), 'OpenAI imports,',
          len(modules(r)), 'OpenAI proof modules,', len(WATCH), 'additional theorem paths')


def save(name, data):
    (E / name).write_text(json.dumps(data, sort_keys=True, ensure_ascii=False, indent=2) + '\n',
                          encoding='utf8', newline='\n')


def main():
    if not __debug__:
        raise RuntimeError('Run with assertions enabled')
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--upstream', type=Path)
    p.add_argument('--port-recipe', type=Path, default=inputs.base.parents[2]/'public-comparison/port435.json')
    p.add_argument('--path', help='Trace a retained OpenAI module or watched theorem')
    p.add_argument('--record', type=Path, help='Directory with the seven modules and trace')
    p.add_argument('--fresh', type=Path, help='Matching replay record for --record')
    p.add_argument('--prepare', type=Path)
    p.add_argument('--build', action='store_true')
    p.add_argument('--lean', default='lean')
    a = p.parse_args()
    if bool(a.record) != bool(a.fresh) or (a.prepare and not a.upstream) or (a.build and not a.prepare):
        p.error('--record requires --fresh, --build requires --prepare, --prepare requires --upstream')
    order, files, m = sources(a.upstream, a.port_recipe)
    if a.record:
        rows = signed.report_build(a.record, files, AFFECTED)
        signed.check_build(rows, files, AFFECTED)
        r = signed.trace(a.record / 'signed-graph.ndjson', order, WATCH)
        check_result(r, order)
        objects = common.read(signed.E / 'build.json')
        objects.update(rows)
        info, log = signed.receipt(a.fresh, r, objects, order, True)
        E.mkdir(exist_ok=True)
        save('manifest.json', m)
        save('build.json', rows)
        save('report.json', r)
        save('replay.json', info)
        (E / 'replay.log').write_text(log, encoding='utf8', newline='\n')
    assert m == common.read(E / 'manifest.json')
    rows = common.read(E / 'build.json')
    signed.check_build(rows, files, AFFECTED)
    r = common.read(E / 'report.json')
    check_result(r, order)
    signed.check_replay(common.read(E / 'replay.json'), inputs.read(E / 'replay.log'), r, rows, True)
    if a.path:
        signed.show(r, a.path)
    if a.prepare:
        if a.build:
            signed.rebuild(a.prepare.resolve(), order, files, a.lean, E, WATCH)
        else:
            inputs.materialize(a.prepare.resolve(), order, files, a.lean, False, False, True)


if __name__ == '__main__':
    main()
