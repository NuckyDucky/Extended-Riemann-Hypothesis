"""Validate the sparse signed proof and reproduce its Lean inputs."""
import argparse
from array import array
from collections import Counter, deque
from graphlib import TopologicalSorter
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys

sys.dont_write_bytecode = True
BASE = Path(__file__).resolve().parent
sys.path.insert(0, str(BASE.parent))
import audit as common
import verify as inputs

E = BASE / 'evidence'
ROOT = 'AxisSigned'
TARGET = 'FieldTarget.AxisSigned.supplied_erh'
ERH = 'OAI.NumberTheory.ExtendedRiemannHypothesis.'
NEW = {'AxisSparse', 'AxisCollision', 'AxisCofinal', 'AxisBudget', ROOT,
       'AxisReflection', 'AxisReflectionScalar', 'AxisReflectionLift', 'AxisResonance'}
DROP = {ERH + name for name in ['Reflection.Fan.Binary', 'Reflection.Fan.Pad',
                                 'Reflection.Fan.Theorem', 'Resonance.Pulse']}
CUT = {'OrbitContext', 'AxisBarrier', 'AxisControl'}
CHECK = NEW | CUT | {'AxisRecurring'}


def save(name, data):
    E.mkdir(exist_ok=True)
    (E / name).write_text(json.dumps(data, indent=2, ensure_ascii=False, sort_keys=True) + '\n',
                          encoding='utf8', newline='\n')


def reduce_sources(project):
    """Select the project lemmas actually needed for the signed assembly."""
    context = project['OrbitContext']
    for part in ['Resonance.Pulse','Reflection.Fan.Theorem']:
        line = 'import OAI.NumberTheory.ExtendedRiemannHypothesis.' + part + '\n'
        assert context.count(line) == 1
        context = context.replace(line, '')
    barrier = project['AxisBarrier'].split('def Barrier (')[0].replace('import OrbitGuard','import OrbitPrices')
    barrier += 'end FieldTarget.AxisBarrier\n\n#print axioms FieldTarget.AxisBarrier.Locked\n#print axioms FieldTarget.AxisBarrier.Split\n'
    control = project['AxisControl'].replace('import AxisRoute\n', '')
    control = (control.split('/-- A persistent excess')[0] + '/-- Loss accounting' +
               control.split('/-- Loss accounting')[1].split('/-- On any fixed regular scale')[0])
    control += 'end FieldTarget.AxisControl\n\n#print axioms FieldTarget.AxisControl.split\n#print axioms FieldTarget.AxisControl.recover\n'
    return {'OrbitContext': context, 'AxisBarrier': barrier, 'AxisControl': control}


def sources(upstream=None, recipe=None):
    _, (_, files) = inputs.verify(upstream, recipe)
    g = common.read(common.E / 'imports.json')
    old = common.read(common.E / 'sources.json')
    g.update({n: s['imports'] for n, s in old['selected'].items()})
    assert {p.stem for p in (BASE / 'source').glob('*.lean')} == NEW
    files.update(reduce_sources(files))
    files.update({n: inputs.read(BASE / 'source' / (n + '.lean')) for n in NEW})
    g.update({n: inputs.imports(files[n]) for n in CUT | NEW})
    names = common.reachable(g, ROOT)
    before = common.imported(True)
    assert common.upstream(before) - common.upstream(names) == DROP
    assert not common.upstream(names) - common.upstream(before)
    assert not {'AxisRoute', 'AxisCylinder', 'OrbitGuard', 'AxisSignal'}.intersection(names)
    ext = {d for n in names for d in g[n] if d not in names}
    assert all(n in old['suppliers'] or n.split('.')[0] in {'Mathlib', 'Batteries', 'Lean'}
               for n in ext), ext - set(old['suppliers'])
    graph = {n: sorted(set(g[n]) & names) for n in sorted(names)}
    order = list(TopologicalSorter(graph).static_order())
    affected = set()
    for n in order:
        if n in NEW | CUT or affected.intersection(graph[n]):
            affected.add(n)
    assert affected == CHECK, sorted(affected ^ CHECK)
    old_build = common.read(common.E / 'selected-build.json')
    hashes = {n: inputs.sha(files[n]) for n in CHECK}
    keep = sorted((names - CHECK))
    manifest = dict(root=ROOT, target=TARGET, changes=hashes,
                    pinnedCommit=old['upstreamCommit'], compiler=old['compiler'],
                    selectedBuildHash=common.text_hash(common.E / 'selected-build.json'),
                    imported=len(names), upstreamImports=len(common.upstream(names)),
                    removed=sorted(before - names), added=sorted(names - before),
                    retainedObjects=common.digest_pairs((n, old_build['objects'][n]) for n in keep),
                    imports={n: g[n] for n in sorted(CHECK)})
    return order, files, manifest


def report_build(work, files, changed=CHECK):
    result = {}
    for n in sorted(changed):
        assert inputs.read(work / (n + '.lean')) == files[n]
        log = inputs.read(work / (n + '-build.log'))
        obj = hashlib.sha256((work / (n + '.olean')).read_bytes()).hexdigest()
        result[n] = dict(log=log, object=obj,
                         axiomAudit=inputs.read(work / (n + '-axioms.log')).strip(),
                         replay=inputs.read(work / (n + '-replay.log')).strip())
    return result


def check_build(rows, files, changed=CHECK):
    assert set(rows) == changed
    total = 0
    for n, data in rows.items():
        assert inputs.digest.fullmatch(data['object'])
        count = inputs.check_reports(n, files[n], data['log'])
        total += count
        assert count > 0 and data['axiomAudit'] == f'AXIOM_ALLOWLIST_PASS {count}'
        assert data['replay'] == 'KERNEL_REPLAY ' + n
    label = 'SIGNED' if changed == CHECK else ('RECEIVER' if changed == RECEIVER else 'RADIX')
    print(label + '_BUILD_PASS', len(rows), 'module replays,', total, 'axiom reports')


def driver():
    template = inputs.read(BASE.parent / 'AxisPaths.lean')
    return (template.replace('import AxisCylinder', 'import AxisSigned')
            .replace(common.TARGET, TARGET).replace('"graph.ndjson"', '"signed-graph.ndjson"'))


def exclude():
    return sorted(set(common.exclusions()) | {common.TARGET,
        'FieldTarget.PrimePairs.AxisRoute.conclusion', 'FieldTarget.AxisSignal.signal',
        'FieldTarget.AxisControl.control', 'FieldTarget.AxisBarrier.supply',
        'FieldTarget.AxisCollision.supplied_erh', 'FieldTarget.AxisWitness.supplied_erh',
        ERH + 'Fan.splitting', ERH + 'Resonance.pulse'})


def wanted():
    local = ('AxisSigned.sufficient AxisSigned.field_of_failure AxisSigned.losing_iff AxisSigned.provided '
             'AxisBudget.transport AxisBudget.promote AxisBudget.of_full AxisCofinal.control '
             'AxisCofinal.revisit AxisCofinal.raw AxisCofinal.upper AxisCofinal.lower '
             'AxisCollision.uniform AxisCollision.wins AxisGrowth.impossible AxisLayer.analytic '
             'AxisMean.select AxisGaussian.pass AxisColor.pick AxisPrice.at_embedding '
             'AxisPrice.individual AxisResonance.pulse AxisResonance.digit AxisReflection.splitting '
             'AxisReflection.binary AxisReflection.scalar AxisReflection.decode OrbitBits.width OrbitBits.sizes OrbitJob.digit')
    pairs = ('AxisSparse.meet AxisSparse.simultaneous AxisSparse.cylinder AxisSparse.checks '
             'AxisSparse.lift_of_exact AxisSparse.conclusion CylinderERH.reverse '
             'CylinderDet.exact_scale_pass CylinderCertified.of_checks')
    return (['FieldTarget.' + n for n in local.split()] +
            ['FieldTarget.PrimePairs.' + n for n in pairs.split()] +
            ['CylinderBand.Twelve.row_dot', 'SuperZeta.Moments.observations_exist',
             ERH + 'hasDigitPrimes', ERH + 'Primes.hecke_hasResidues'])



def construction_calls(names, owners, edges, index, split):
    """Which direct inputs to wins reach each construction-only OpenAI module?"""
    stage = index['FieldTarget.AxisCollision.wins']
    # Keep paths that bypass wins out of the exclusive counts. Searching
    # from the root up to that boundary must leave precisely the receiver.
    seen = set()
    todo = [0]
    while todo:
        i = todo.pop()
        if i not in seen:
            seen.add(i)
            if i != stage:
                todo.extend(edges[i])
    rest = common.upstream(owners[i] for i in seen)
    assert rest == set(split['shared']) | set(split['sufficientOnly'])
    routes = {m: [] for m in split['providedOnly']}
    for j in edges[stage]:
        # An already visited declaration outside wins brings no new
        # modules. Do keep every distinct entry into a shared subgraph.
        visited = set()
        included = set()
        todo = [j]
        while todo:
            i = todo.pop()
            if i in seen or i in visited:
                continue
            visited.add(i)
            if owners[i] in routes:
                included.add(owners[i])
            todo.extend(edges[i])
        for m in included:
            routes[m].append(names[j])
    assert all(routes.values())
    return {m: sorted(v) for m, v in routes.items()}


def call_counts(routes):
    alone = Counter(v[0] for v in routes.values() if len(v) == 1)
    multiple = sum(len(v) > 1 for v in routes.values())
    return dict(single=dict(sorted(alone.items())), multiple=multiple)


def module_paths(parent, edges, body, names, owners, kinds):
    """Prefer a chain of theorem values. Include kernel-only uses as well."""
    all_parents = {0: -1}
    for i, row in enumerate(edges):
        assert i in all_parents
        for j in row:
            all_parents.setdefault(j, i)
    reps = {}
    for i in list(parent) + list(range(len(names))):
        m = owners[i]
        if not m.startswith('OAI.'):
            continue
        rank = 0 if i not in parent else (2 if kinds[i] == 'theorem' else 1)
        if m not in reps or rank > reps[m][0]:
            reps[m] = (rank, i)
    ids, nodes, targets = {}, [], {}

    def record(i, prev):
        if i == -1:
            return -1
        j = prev[i]
        ref = record(j, prev)
        kind = 'root' if j == -1 else ('value' if i in body[j] else 'kernel')
        key = (ref, kind, names[i], owners[i])
        if key not in ids:
            ids[key] = len(nodes)
            nodes.append(list(key))
        return ids[key]

    for m, (rank, i) in sorted(reps.items()):
        targets[m] = record(i, parent if rank else all_parents)
    return {'nodes': nodes, 'targets': targets}


def lookup(r, m):
    index = r['atlas']
    steps = []
    pos = index['targets'][m]
    while pos != -1:
        node = index['nodes'][pos]
        assert -1 <= node[0] < pos
        steps.append(node)
        pos = node[0]
    return steps[::-1]


def show(r, label):
    keys = list(r['atlas']['targets']) + list(r['paths'])
    matches = [n for n in keys if n == label or n.endswith('.' + label)]
    if len(matches) != 1:
        raise ValueError(f'{len(matches)} matches for {label}. Use a longer name or inspect evidence/report.json.')
    n = matches[0]
    if n in r['paths']:
        for x, m in r['paths'][n]:
            print(x, '[' + m + ']')
    else:
        for k, group in r['split'].items():
            if n in group:
                print(k, n)
        if n in r['constructionEntries']:
            print('via', ', '.join(r['constructionEntries'][n]))
        for _, kind, x, m in lookup(r, n):
            print(kind, x, '[' + m + ']')


def trace(path, modules, extra_paths=()):
    names, owners, edges, body, kinds = [], [], [], [], []
    with path.open(encoding='utf8') as f:
        assert sorted(json.loads(next(f))) == common.ALLOWED
        loaded = set(json.loads(next(f)))
        assert set(modules) <= loaded
        assert common.upstream(loaded) == common.upstream(modules)
        for line in f:
            n, m, k, links, value = json.loads(line)
            assert m in loaded and set(value) <= set(links)
            assert k == 'theorem' or not value
            names.append(n)
            owners.append(m)
            edges.append(array('I', links))
            body.append(value)
            kinds.append(k)
    index = {n: i for i, n in enumerate(names)}
    assert len(index) == len(names)
    assert (names[0], owners[0], kinds[0]) == (TARGET, ROOT, 'theorem')
    assert sorted(n for n, k in zip(names, kinds) if k == 'axiom') == common.ALLOWED
    assert not set(index).intersection(exclude()), set(index).intersection(exclude())

    def reach(n):
        seen = set()
        todo = [index[n]]
        while todo:
            i = todo.pop()
            if i not in seen:
                seen.add(i)
                todo.extend(edges[i])
        return seen
    full = reach(TARGET)
    assert len(full) == len(names)
    parts = {}
    sets = {}
    for label in ['supplied_erh', 'sufficient', 'provided', 'field_of_failure', 'Criterion']:
        ids = full if label == 'supplied_erh' else reach('FieldTarget.AxisSigned.' + label)
        counts = Counter(owners[i] for i in ids)
        oai = common.upstream(counts)
        sets[label] = oai
        parts[label] = dict(declarations=len(ids), modules=len(counts),
                            upstreamModules=len(oai), upstreamNames=sum(counts[m] for m in oai))
    a, b = sets['sufficient'], sets['provided']
    assert a | b == sets['supplied_erh']
    split = {'sufficientOnly': sorted(a - b), 'providedOnly': sorted(b - a), 'shared': sorted(a & b)}
    paths = {}
    parent = {0: -1}
    queue = deque([0])
    while queue:
        i = queue.popleft()
        for j in body[i]:
            if j not in parent:
                queue.append(j)
                parent[j] = i
    for n in [*wanted(), *extra_paths]:
        i = index[n]
        assert i in parent and kinds[i] == 'theorem', n
        chain = []
        while i != -1:
            chain.append([names[i], owners[i]])
            i = parent[i]
        paths[n] = chain[::-1]
    entries = construction_calls(names, owners, edges, index, split)
    sufficient = reach('FieldTarget.AxisSigned.sufficient')
    return dict(sufficientNames=common.digest_pairs((names[i], '') for i in sufficient),
                sufficientDigest=common.digest_pairs((names[i], owners[i]) for i in sufficient),
                constructionEntries=entries, entryCounts=call_counts(entries),
                target=TARGET, traceSha256=inputs.sha(driver()), parts=parts, split=split,
                closureDigest=common.digest_pairs(zip(names, owners)), excluded=exclude(),
                axioms=common.ALLOWED, paths=paths,
                atlas=module_paths(parent, edges, body, names, owners, kinds),
                comparison=common.comparison(common.upstream(loaded), a | b))


def check_report(r, names, extra_paths=()):
    assert r['target'] == TARGET and r['traceSha256'] == inputs.sha(driver())
    assert r['axioms'] == common.ALLOWED and r['excluded'] == exclude()
    sections = [set(x) for x in r['split'].values()]
    assert sum(map(len, sections)) == len(set.union(*sections))
    total = set.union(*sections)
    assert len(total) == r['parts']['supplied_erh']['upstreamModules']
    assert len(total) - len(r['split']['providedOnly']) == r['parts']['sufficient']['upstreamModules']
    assert len(total) - len(r['split']['sufficientOnly']) == r['parts']['provided']['upstreamModules']
    assert r['comparison'] == common.comparison(common.upstream(names), total)
    prior = set(common.read(common.E / 'selected-report.json')['upstreamProof'])
    assert total <= prior and not DROP.intersection(total)
    entries = r['constructionEntries']
    assert set(entries) == set(r['split']['providedOnly'])
    assert all(v and v == sorted(set(v)) for v in entries.values())
    assert call_counts(entries) == r['entryCounts']
    assert set(r['atlas']['targets']) == total
    for m in total:
        steps = lookup(r, m)
        assert steps[0] == [-1, 'root', TARGET, ROOT] and steps[-1][-1] == m
        assert all(n[1] in ('value','kernel') for n in steps[1:])
    assert set(r['paths']) == set(wanted()).union(extra_paths)
    for n, steps in r['paths'].items():
        assert steps[0] == [TARGET, ROOT] and steps[-1][0] == n
        assert not {k for k, _ in steps}.intersection(exclude())
        assert all(m in names or m == 'CylinderTwelve' for _, m in steps), n
    print('SIGNED_TRACE_PASS', r['parts']['supplied_erh'], len(r['paths']), 'paths,',
          len(exclude()), 'named exclusions,', len(r['split']['providedOnly']), 'construction only')


def check_replay(info, log, r, rows, recorded):
    full = r['parts']['supplied_erh']
    assert info['status'] == 'PASS' and info['exitCode'] == 0 and info['LEAN_NUM_THREADS'] == 1
    assert inputs.lean_commit in info['version'] and info['axioms'] == common.ALLOWED
    assert info['closureCount'] == full['declarations'] and info['moduleCount'] == full['modules']
    assert info['closureDigest'] == r['closureDigest']
    assert inputs.sha(log) == info['log']
    n = full['declarations']
    lines = log.splitlines()
    assert lines[:3] == [f'CLOSURE {n} GROUP_ENQUEUES 0', f'REPLAY {n - 3} TRUST 0', 'REPLAY_DONE']
    assert sorted(lines[3:-1]) == ['AXIOM ' + name for name in common.ALLOWED]
    assert lines[-1] == info['rootCheck'] == (
        f"FINAL {info['finalCount']} ROOT {TARGET} TYPE ExtendedRiemannHypothesis.Statement BODY_EQUAL")
    if recorded:
        assert info['inputs']['root'][ROOT][ROOT + '.olean'] == rows[ROOT]['object']
        assert info['version'] == common.read(common.E / 'sources.json')['compiler']
    for k, name in [('driver', 'Fresh.lean'), ('script', 'fresh_replay.py'), ('helper', 'dependencies.py')]:
        src = inputs.read(BASE.parents[1] / 'audit' / name)
        forms = (src, src.removesuffix('\n') + '\r\n', src.replace('\n', '\r\n'))
        assert info['inputs'][k] in {inputs.sha(x) for x in forms}
    print('SIGNED_KERNEL_RECORD_PASS', info['rootCheck'])


def receipt(folder, r, rows, order, recorded):
    info = common.read(folder / 'fresh_receipt.json')
    info.pop('command')
    log = inputs.read(folder / 'fresh_run.log')
    with (folder / 'fresh_closure.ndjson').open('rb') as f:
        assert hashlib.file_digest(f, 'sha256').hexdigest() == info['closureSha256']
    with (folder / 'fresh_closure.ndjson').open(encoding='utf8') as f:
        info['closureDigest'] = common.digest_pairs(json.loads(s) for s in f)
    # Bind each reachable module from the port or the project input graph
    # to the recorded object, beyond checking just the root object.
    if recorded:
        snapshot = common.read(folder / 'fresh_modules.json')
        assert snapshot['closureSha256'] == info['closureSha256']
        assert snapshot['moduleCount'] == info['moduleCount']
        objects = common.read(common.E / 'selected-build.json')['objects']
        objects.update({n: v['object'] for n, v in rows.items()})
        used = set(snapshot['modules']).intersection(order)
        for n in used:
            assert snapshot['modules'][n][n.split('.')[-1] + '.olean'] == objects[n], n
        assert common.upstream(used) == {m for v in r['split'].values() for m in v}
        info['verifiedObjectCount'] = len(used)
        info['verifiedObjectDigest'] = common.digest_pairs((n, objects[n]) for n in used)
    check_replay(info, log, r, rows, recorded)
    return info, log


def rebuild(work, order, files, lean, evidence=E, extra_paths=()):
    inputs.materialize(work, order, files, lean, True, False, True)
    prefix = Path(subprocess.check_output([lean, '--print-prefix'], text=True).strip()).resolve()
    exe = prefix / 'bin' / ('lean.exe' if os.name == 'nt' else 'lean')
    audit = work / 'audit'
    audit.mkdir()
    for name in ['dependencies.py', 'Trace.lean', 'Fresh.lean', 'fresh_replay.py', 'fresh_modules.py']:
        shutil.copyfile(BASE.parents[1] / 'audit' / name, audit / name)
    paths = [str(work / 'lib')] + [str(Path(p).resolve()) for p in
             os.environ.get('LEAN_PATH', '').split(os.pathsep) if p] + [str(prefix / 'lib/lean')]
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(paths), LEAN_NUM_THREADS='1')
    (audit / 'SignedPaths.lean').write_text(driver(), encoding='utf8')
    subprocess.run([exe, '-j1', '--tstack=65536', '-DwarningAsError=true', '-DautoImplicit=false',
                    'SignedPaths.lean'], cwd=audit, env=env, check=True)
    r = trace(audit / 'signed-graph.ndjson', order, extra_paths)
    check_report(r, order, extra_paths)
    expected = common.read(evidence / 'report.json')
    for key in ['closureDigest', 'parts', 'split', 'target', 'axioms', 'excluded', 'comparison', 'constructionEntries', 'sufficientNames', 'sufficientDigest']:
        assert r[key] == expected[key], key
    args = ['--label', 'signed', '--lean', str(exe), '--lean-path', env['LEAN_PATH']]
    for tool, extra in [('fresh_replay.py', ['--module', ROOT, '--target', TARGET]), ('fresh_modules.py', [])]:
        subprocess.run([sys.executable, '-B', '-X', 'utf8', tool, *args, *extra], env=env, cwd=audit, check=True)
    receipt(audit / 'fresh_signed', r, {}, order, False)
    print('Rebuilt the signed graph and reproduced the trust-zero closure.')


def receiver_only(files):
    """Use the very same proofs up to sufficient, omitting the supplier."""
    head = ('import AxisBarrier\n'
            'import ' + ERH + 'Pressure.Mask.Theorem\n\n')
    a = files['AxisCollision']
    a = head + a[a.index('/-!'):a.index('attribute [local instance] readKnowledge')]
    a += 'end FieldTarget.AxisCollision\n\n#print axioms FieldTarget.AxisCollision.uniform\n'
    b = files['AxisSigned'].split('theorem provided : Criterion')[0]
    b += ('end FieldTarget.AxisSigned\n\n#print axioms FieldTarget.AxisSigned.sufficient\n'
          '#print axioms FieldTarget.AxisSigned.losing_iff\n'
          '#print axioms FieldTarget.AxisSigned.field_of_failure\n')
    d = files['AxisCofinal'].replace('attribute [local instance] readKnowledge\n', '')
    return {'AxisCollision': a, 'AxisSigned': b, 'AxisCofinal': d}


def receiver_graph(files, manifest):
    g = common.read(common.E / 'imports.json')
    g.update({n: s['imports'] for n, s in common.read(common.E / 'sources.json')['selected'].items()})
    g.update(manifest['imports'])
    edits = receiver_only(files)
    g.update({n: inputs.imports(s) for n, s in edits.items()})
    names = common.reachable(g, ROOT)
    assert not {'AxisResonance', 'AxisPriceFinite', 'OrbitContext'}.intersection(names)
    graph = {n: sorted(set(g[n]) & names) for n in sorted(names)}
    order = list(TopologicalSorter(graph).static_order())
    return order, {**files, **edits}


def receiver_driver():
    return (driver().replace('AxisSigned.supplied_erh', 'AxisSigned.sufficient')
            .replace('signed-graph.ndjson', 'receiver-graph.ndjson'))


def receiver_trace(path, order, r):
    with path.open(encoding='utf8') as f:
        assert sorted(json.loads(next(f))) == common.ALLOWED
        loaded = set(json.loads(next(f)))
        assert set(order) <= loaded and common.upstream(loaded) == common.upstream(order)
        pairs = []
        for line in f:
            n, m, _, _, _ = json.loads(line)
            assert n not in {'FieldTarget.AxisSigned.supplied_erh', 'FieldTarget.AxisSigned.provided',
                             'FieldTarget.AxisCollision.wins'}
            pairs.append((n, m))
    assert pairs[0] == ('FieldTarget.AxisSigned.sufficient', ROOT)
    assert len(pairs) == r['parts']['sufficient']['declarations']
    assert len(set(n for n, _ in pairs)) == len(pairs)
    assert common.digest_pairs((n, '') for n, _ in pairs) == r['sufficientNames']
    # Lean creates this equation in the first module which asks for it.
    # Keep the raw digest and check the one provenance change separately.
    eq = ERH + 'gain.eq_1'
    assert (eq, 'AxisCollision') in pairs
    shared_owner = ERH + 'DigitSum.Carry'
    assert common.digest_pairs((n, shared_owner if n == eq else m) for n, m in pairs) == r['sufficientDigest']
    mods = common.upstream(m for n, m in pairs)
    assert mods == (set(r['split']['shared']) | set(r['split']['sufficientOnly'])) - {shared_owner}
    assert not set(r['split']['providedOnly']).intersection(mods)
    overlap = set(r['split']['providedOnly']).intersection(loaded)
    assert overlap == {ERH + 'Price.View.Move'}
    print('ISOLATED_RECEIVER_PASS', len(pairs), 'declarations,', len(mods), 'OpenAI proof modules,',
          len(common.upstream(loaded)), 'OpenAI imports')
    return dict(target=pairs[0][0], declarations=len(pairs), modules=len({m for n, m in pairs}),
                upstreamModules=sorted(mods), upstreamImports=sorted(common.upstream(loaded)),
                importedOnlyFromConstruction=sorted(overlap), rootNameDigest=r['sufficientNames'],
                closureDigest=common.digest_pairs(pairs), originChange=[eq, shared_owner, 'AxisCollision'])


def build_receiver(work, order, files, lean, r):
    inputs.materialize(work, order, files, lean, True, False, True)
    prefix = Path(subprocess.check_output([lean, '--print-prefix'], text=True).strip()).resolve()
    exe = prefix / 'bin' / ('lean.exe' if os.name == 'nt' else 'lean')
    audit = work / 'audit'
    audit.mkdir()
    paths = [str(work / 'lib')] + [str(Path(p).resolve()) for p in
             os.environ.get('LEAN_PATH', '').split(os.pathsep) if p] + [str(prefix / 'lib/lean')]
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(paths), LEAN_NUM_THREADS='1')
    (audit / 'ReceiverPaths.lean').write_text(receiver_driver(), encoding='utf8')
    subprocess.run([exe, '-j1', '--tstack=65536', '-DwarningAsError=true', '-DautoImplicit=false',
                    'ReceiverPaths.lean'], cwd=audit, env=env, check=True)
    assert receiver_trace(audit / 'receiver-graph.ndjson', order, r) == common.read(E / 'receiver.json')['trace']


RECEIVER = {'AxisCollision', 'AxisBudget', 'AxisCofinal', 'AxisSigned'}


def check_isolation(data, r, order, files):
    assert {n: inputs.sha(files[n]) for n in RECEIVER} == data['sources']
    check_build(data['build'], files, RECEIVER)
    entry = data['trace']
    assert entry['target'] == 'FieldTarget.AxisSigned.sufficient'
    assert entry['declarations'] == r['parts']['sufficient']['declarations']
    assert entry['rootNameDigest'] == r['sufficientNames']
    assert inputs.digest.fullmatch(entry['closureDigest'])
    carry = ERH + 'DigitSum.Carry'
    assert entry['originChange'] == [ERH + 'gain.eq_1', carry, 'AxisCollision']
    expected = (set(r['split']['sufficientOnly']) | set(r['split']['shared'])) - {carry}
    assert entry['upstreamModules'] == sorted(expected)
    assert entry['upstreamImports'] == sorted(common.upstream(order))
    assert entry['importedOnlyFromConstruction'] == sorted(set(r['split']['providedOnly']).intersection(order))
    print('RECEIVER_RECORD_PASS', entry['declarations'], 'declarations,', len(expected), 'OpenAI proof modules,',
          len(entry['upstreamImports']), 'OpenAI imports')


def main():
    if not __debug__:
        raise RuntimeError('Run with assertions enabled')
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--upstream', type=Path, help='Pinned upstream lean/ directory')
    p.add_argument('--port-recipe', type=Path, default=inputs.base.parents[2]/'public-comparison/port435.json')
    p.add_argument('--prepare', type=Path, help='Materialize the signed sources in a new directory')
    p.add_argument('--build', action='store_true', help='Also rebuild, trace and replay the entire signed root')
    p.add_argument('--receiver', action='store_true', help='Prepare just Criterion → ERH in a separate build')
    p.add_argument('--isolated', type=Path, help='Independent receiver build directory for --record')
    p.add_argument('--lean', default='lean')
    p.add_argument('--path', help='show a path by module or watched theorem suffix')
    p.add_argument('--record', type=Path, help='Record the incremental build and graph from this directory')
    p.add_argument('--fresh', type=Path, help='Matching fresh replay directory for --record')
    a = p.parse_args()
    if bool(a.record) != bool(a.isolated) or (a.receiver and not a.prepare):
        p.error('--record requires --isolated, --receiver requires --prepare')
    if bool(a.record) != bool(a.fresh) or (a.prepare and not a.upstream) or (a.build and not a.prepare):
        p.error('--record requires --fresh, --build requires --prepare, --prepare requires --upstream')
    order, files, m = sources(a.upstream, a.port_recipe)
    ro, rf = receiver_graph(files, m)
    if a.record:
        rows = report_build(a.record, files)
        check_build(rows, files)
        r = trace(a.record / 'signed-graph.ndjson', order)
        check_report(r, order)
        rec = dict(sources={n: inputs.sha(rf[n]) for n in RECEIVER},
                   build=report_build(a.isolated, rf, RECEIVER),
                   trace=receiver_trace(a.isolated / 'receiver-graph.ndjson', ro, r))
        check_isolation(rec, r, ro, rf)
        info, log = receipt(a.fresh, r, rows, order, True)
        save('receiver.json', rec)
        save('manifest.json', m)
        save('build.json', rows)
        save('report.json', r)
        save('replay.json', info)
        (E / 'replay.log').write_text(log, encoding='utf8', newline='\n')
    assert m == common.read(E / 'manifest.json')
    rows = common.read(E / 'build.json')
    check_build(rows, files)
    r = common.read(E / 'report.json')
    check_report(r, order)
    check_replay(common.read(E / 'replay.json'), inputs.read(E / 'replay.log'), r, rows, True)
    check_isolation(common.read(E / 'receiver.json'), r, ro, rf)
    print('SIGNED_SOURCE_PASS', m['imported'], 'source modules,', m['upstreamImports'], 'OpenAI')
    if a.path:
        show(r, a.path)
    if a.receiver:
        if a.build:
            build_receiver(a.prepare.resolve(), ro, rf, a.lean, r)
        else:
            inputs.materialize(a.prepare.resolve(), ro, rf, a.lean, False, False, True)
    elif a.prepare:
        if a.build:
            rebuild(a.prepare.resolve(), order, files, a.lean)
        else:
            inputs.materialize(a.prepare.resolve(), order, files, a.lean, False, False, True)


if __name__ == '__main__':
    main()
