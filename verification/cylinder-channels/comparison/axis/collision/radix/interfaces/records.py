"""Shared source, graph and trust-zero audit for builds derived from the two-input proof.

Each caller supplies the Lean root, exact type, modules, watched paths, exclusions
and source transformation. Recorded checks are distinct from a clean rebuild.
"""
import argparse
from collections import Counter, deque
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
import verify_radix as p
from verify_radix import common, inputs, signed


AUDIT = signed.BASE.parents[1] / 'audit'


def trace(v, path, order):
    with path.open(encoding='utf8') as f:
        axioms = sorted(json.loads(next(f)))
        loaded = set(json.loads(next(f)))
        assert set(order) <= loaded and common.upstream(loaded) == common.upstream(order)
        assert loaded.isdisjoint(v.REPLACED)
        names, owners, kinds, edges, body = zip(*(json.loads(s) for s in f))
    index = {n: i for i, n in enumerate(names)}
    assert len(index) == len(names) == v.DECLS and set(owners) <= loaded
    assert (names[0], owners[0], kinds[0]) == (v.TARGET, v.ROOT, 'theorem')
    assert sorted(n for n, k in zip(names, kinds) if k == 'axiom') == axioms == common.ALLOWED
    assert set(index).isdisjoint(v.EXCLUDE) and v.REQUIRED <= index.keys()
    # Check each declaration has been discovered from the root by the time
    # it is emitted. The driver serializes its queue in discovery order.
    seen = {0}
    for i, (links, values, kind) in enumerate(zip(edges, body, kinds)):
        assert i in seen and set(values) <= set(links) and (kind == 'theorem' or not values)
        seen.update(links)
    assert len(seen) == len(names)
    parent = {0: -1}
    todo = deque([0])
    while todo:
        i = todo.popleft()
        for j in body[i]:
            if j not in parent:
                parent[j] = i
                todo.append(j)
    paths = {}
    for n in v.WATCH:
        i = index[n]
        assert kinds[i] == 'theorem' and i in parent, n
        route = []
        while i != -1:
            route.append([names[i], owners[i]])
            i = parent[i]
        paths[n] = route[::-1]
    proof = common.upstream(owners)
    return dict(target=v.TARGET, axioms=axioms, excluded=v.EXCLUDE, paths=paths,
                declarations=len(names), modules=len(set(owners)), upstreamModules=len(proof),
                closureDigest=common.digest_pairs(zip(names, owners)),
                objects=sorted(set(order).intersection(owners)), removed=v.removed(proof),
                atlas=signed.module_paths(parent, edges, body, names, owners, kinds))


def check_trace(v, r, order):
    assert r['target'] == v.TARGET and r['excluded'] == v.EXCLUDE and r['axioms'] == common.ALLOWED
    assert r['declarations'] == v.DECLS and r['modules'] == v.MODULES
    assert inputs.digest.fullmatch(r['closureDigest'])
    objects = set(r['objects'])
    assert r['objects'] == sorted(objects) and v.ROOT in objects and objects <= set(order)
    proof = common.upstream(objects)
    assert len(proof) == r['upstreamModules'] == v.PROOF and v.removed(proof) == r['removed']
    assert set(r['atlas']['targets']) == proof
    for m in proof:
        steps = signed.lookup(r, m)
        assert steps[0] == [-1, 'root', v.TARGET, v.ROOT] and steps[-1][-1] == m
        assert all(k in ('kernel', 'value') and n not in v.EXCLUDE for _, k, n, _ in steps[1:])
    assert set(r['paths']) == set(v.WATCH)
    external = getattr(v, 'EXTERNAL_PATHS', {})
    assert external.keys() <= set(v.WATCH)
    for n, steps in r['paths'].items():
        assert steps[0] == [v.TARGET, v.ROOT] and steps[-1][0] == n
        assert all(x not in v.EXCLUDE and (m in objects or m == 'CylinderTwelve'
                   or external.get(x) == m) for x, m in steps)
        if n in external:
            assert steps[-1][1] == external[n]
    print(v.LABEL + '_TRACE_PASS', len(r['paths']), 'theorem paths,', v.DECLS, 'declarations,',
          len(common.upstream(order)), 'OpenAI imports,', v.PROOF, 'OpenAI proof modules')


def digest(path):
    with path.open('rb') as f:
        return hashlib.file_digest(f, 'sha256').hexdigest()


def check_replay(v, info, log, r, row, recorded):
    assert 'command' not in info and info['status'] == 'PASS' and info['exitCode'] == 0
    assert info['LEAN_NUM_THREADS'] == 1 and inputs.lean_commit in info['version']
    assert info['axioms'] == common.ALLOWED and info['closureCount'] == r['declarations']
    assert info['moduleCount'] == r['modules'] and info['closureDigest'] == r['closureDigest']
    assert inputs.digest.fullmatch(info['closureSha256']) and inputs.sha(log) == info['log']
    lines = log.splitlines()
    assert lines[:3] == [f'CLOSURE {v.DECLS} GROUP_ENQUEUES 0', f'REPLAY {v.DECLS - 3} TRUST 0', 'REPLAY_DONE']
    assert sorted(lines[3:-1]) == ['AXIOM ' + n for n in common.ALLOWED]
    typ = v.TYPE
    assert lines[-1] == info['rootCheck'] == f"FINAL {info['finalCount']} ROOT {v.TARGET} TYPE {typ} BODY_EQUAL"
    assert info['inputs']['root'][v.ROOT][v.ROOT + '.olean'] == row['object']
    for k, name in [('driver', 'Fresh.lean'), ('script', 'fresh_replay.py'), ('helper', 'dependencies.py')]:
        src = inputs.read(AUDIT / name)
        assert info['inputs'][k] in {inputs.sha(x) for x in
                                    (src, src.removesuffix('\n') + '\r\n', src.replace('\n', '\r\n'))}
    if recorded:
        parent = common.read(p.E / 'replay.json')
        assert info['version'] == parent['version']
        assert info['inputs']['compilerExe'] == parent['inputs']['compilerExe']
        objects = v.expected_objects(row, r)
        assert info['verifiedObjectCount'] == len(objects) == len(r['objects'])
        assert info['verifiedObjectDigest'] == common.digest_pairs(objects.items())
    print(v.LABEL + '_KERNEL_RECORD_PASS', info['rootCheck'])


def receipt(v, folder, r, row, order, recorded):
    info = common.read(folder / 'fresh_receipt.json')
    assert info.pop('command')[-2:] == [v.ROOT, v.TARGET]
    log = inputs.read(folder / 'fresh_run.log')
    closure = folder / 'fresh_closure.ndjson'
    assert digest(closure) == info['closureSha256']
    with closure.open(encoding='utf8') as f:
        pairs = [json.loads(line) for line in f]
    assert pairs[0] == [v.TARGET, v.ROOT] and len(pairs) == r['declarations']
    info['closureDigest'] = common.digest_pairs(pairs)
    snapshot = common.read(folder / 'fresh_modules.json')
    assert snapshot['closureSha256'] == info['closureSha256']
    assert snapshot['moduleCount'] == info['moduleCount']
    assert set(snapshot['modules']) == {m for _, m in pairs}
    assert sorted(set(order).intersection(snapshot['modules'])) == r['objects']
    observed = {n: snapshot['modules'][n][n.split('.')[-1] + '.olean'] for n in r['objects']}
    assert observed[v.ROOT] == row['object']
    if recorded:
        expected = v.expected_objects(row, r)
        for n, h in observed.items():
            assert h == expected[n], n
    info['verifiedObjectCount'] = len(observed)
    info['verifiedObjectDigest'] = common.digest_pairs(observed.items())
    check_replay(v, info, log, r, row, recorded)
    return info, log


def compare_graph(v, path, order, saved):
    fresh = trace(v, path, order)
    check_trace(v, fresh, order)
    # Equally short paths can differ if Lean enumerates references in a different order.
    for key in saved.keys() - {'paths', 'atlas'}:
        assert saved[key] == fresh[key], key
    return fresh


def rebuild(v, work, order, files, lean, saved):
    inputs.materialize(work, order, files, lean, True, False, True)
    prefix = Path(subprocess.check_output([lean, '--print-prefix'], text=True).strip()).resolve()
    exe = prefix / 'bin' / ('lean.exe' if os.name == 'nt' else 'lean')
    audit = work / 'audit'
    audit.mkdir()
    for name in ['dependencies.py', 'Trace.lean', 'Fresh.lean', 'fresh_replay.py', 'fresh_modules.py']:
        shutil.copyfile(AUDIT / name, audit / name)
    paths = [str(work / 'lib')] + [str(Path(pth).resolve()) for pth in
             os.environ.get('LEAN_PATH', '').split(os.pathsep) if pth] + [str(prefix / 'lib/lean')]
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(paths), LEAN_NUM_THREADS='1')
    shutil.copyfile(v.HERE / v.DRIVER, audit / v.DRIVER)
    subprocess.run([exe, '-j1', '--tstack=65536', '-DwarningAsError=true', '-DautoImplicit=false',
                    v.DRIVER], cwd=audit, env=env, check=True)
    r = compare_graph(v, audit / v.GRAPH, order, saved)
    args = ['--label', v.LABEL, '--lean', str(exe), '--lean-path', env['LEAN_PATH']]
    for tool, extra in [('fresh_replay.py', ['--module', v.ROOT, '--target', v.TARGET]), ('fresh_modules.py', [])]:
        subprocess.run([sys.executable, '-B', '-X', 'utf8', tool, *args, *extra], env=env, cwd=audit, check=True)
    row = {'object': digest(work / 'lib' / (v.ROOT + '.olean'))}
    receipt(v, audit / ('fresh_' + v.LABEL), r, row, order, False)


def record(v, work, folder, order, files, manifest):
    row = v.build_record(work)
    v.check_build(row, files)
    r = trace(v, work / v.GRAPH, order)
    check_trace(v, r, order)
    info, log = receipt(v, folder, r, row, order, True)
    v.E.mkdir(exist_ok=True)
    for key, data in [('manifest', manifest), ('build', row), ('report', r), ('replay', info)]:
        (v.E / (key + '.json')).write_text(json.dumps(data, sort_keys=True, ensure_ascii=False, indent=2)
                                         + '\n', encoding='utf8', newline='\n')
    (v.E / 'replay.log').write_text(log, encoding='utf8', newline='\n')


def main(v):
    if not __debug__:
        raise RuntimeError('Run with assertions enabled')
    parser = argparse.ArgumentParser(description=v.__doc__)
    parser.add_argument('--upstream', type=Path)
    parser.add_argument('--port-recipe', type=Path, default=inputs.base.parents[2]/'public-comparison/port435.json')
    parser.add_argument('--prepare', type=Path)
    parser.add_argument('--build', action='store_true')
    parser.add_argument('--lean', default='lean')
    parser.add_argument('--graph', type=Path, help='Recheck an independent graph file')
    parser.add_argument('--path', help='Show a named theorem path or a retained OpenAI module path')
    parser.add_argument('--record', type=Path, help='Record the incremental build and trace from this directory')
    parser.add_argument('--fresh', type=Path, help='Matching trust-zero replay and module snapshot')
    a = parser.parse_args()
    if bool(a.record) != bool(a.fresh) or (a.prepare and not a.upstream) or (a.build and not a.prepare):
        parser.error('--record requires --fresh, --build requires --prepare, --prepare requires --upstream')
    order, files, manifest = v.sources(a.upstream, a.port_recipe)
    if a.record:
        record(v, a.record, a.fresh, order, files, manifest)
    assert manifest == common.read(v.E / 'manifest.json')
    row = common.read(v.E / 'build.json')
    v.check_build(row, files)
    r = common.read(v.E / 'report.json')
    check_trace(v, r, order)
    check_replay(v, common.read(v.E / 'replay.json'), inputs.read(v.E / 'replay.log'), r, row, True)
    if a.graph:
        compare_graph(v, a.graph, order, r)
    if a.path:
        signed.show(dict(r, split={'retained': r['atlas']['targets']}, constructionEntries={}), a.path)
    if a.prepare:
        if a.build:
            rebuild(v, a.prepare.resolve(), order, files, a.lean, r)
        else:
            inputs.materialize(a.prepare.resolve(), order, files, a.lean, False, False, True)
