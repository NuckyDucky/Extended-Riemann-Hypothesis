"""Offline source reconstruction and optional Lean 4.37 replay in a new directory.

Run Verify.py first. No downloads or edits to existing packages. The two
external source directories follow verification/finite-grid-437/source.
"""
import argparse
from graphlib import TopologicalSorter
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import re
import subprocess
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
A = HERE / 'orb-arithmetic27'
B = HERE / 'orb-reinforce28'
TARGETS = ROOT / 'verification/target-replay-437'
spec = importlib.util.spec_from_file_location('target_replay', TARGETS / 'build.py')
target = importlib.util.module_from_spec(spec)
spec.loader.exec_module(target)
grid = target.grid
base = grid.base
check = grid.check
digest = grid.digest
STAGES = ['Interface', 'ViewSum', 'LayoutSum', 'Sampling', 'Numeric', 'Scale', 'Residue', 'Generate']


def read(p):
    return p.read_text(encoding='utf-8-sig')


def json_data(p):
    return json.loads(read(p))


def upstream(args):
    expected = {}
    for file in (A / 'rate/upstream.tsv', B / 'supported/additional.tsv'):
        for line in read(file).splitlines():
            n, _, role, _, checksum = line.split('\t')
            if role == 'source':
                check(n not in expected, f'Repeated source {n}')
                expected[n] = checksum
    check(len(expected) == 2411, 'Different upstream scope')
    shared = grid.sources(args)
    data = {n: v for n, v in shared.items() if n in expected}
    check(len(data) == 2391, 'Wrong grid intersection')
    additional = set(expected) - set(data)
    edits = grid.patches(TARGETS / 'lean437.patch')
    for row in target.inventory():
        n, origin, method, before, after = row.split('\t')
        if n not in additional:
            continue
        check(n not in data and origin == '@openai' and method in ('-', 'targets'), n)
        rel = base.module_path(n).as_posix()
        raw = grid.lf(grid.source_path(args.openai, rel))
        check(digest(raw) == before, f'Original source mismatch {n}')
        if method == 'targets':
            raw = target.overlay._apply(raw.decode(), edits.pop(rel))
        check(digest(raw) == after, f'Port mismatch {n}')
        data[n] = raw
    check({n: digest(v) for n, v in data.items()} == expected, 'Shared source hashes changed')
    print('Pinned shared project sources verified  2391 + 20 = 2411')
    return data


def imports(data):
    deps = set()
    for line in base.IMPORT.findall(data.decode('utf-8-sig')):
        for n in line.split('--', 1)[0].split():
            if n != 'all' and n.split('.')[0] not in grid.LIBRARIES:
                deps.add(n)
    return deps


def local():
    old, new = {}, {}
    for n, record in json_data(B / 'supported/files.json').items():
        raw = (A / f'{n}.lean').read_bytes()
        check(digest(raw) == record['source'], f'Source mismatch {n}')
        old[n] = raw
    check(len(old) == 544, 'Different baseline')
    for file in sorted(B.glob('*.receipt.json')):
        receipt = json_data(file)
        if not receipt['outputs']:
            continue
        name = file.name.split('.')[0]
        raw = (B / (name + '.lean')).read_bytes()
        check(digest(raw) == receipt['source'].lower() and receipt['exit'] == 0, name)
        check(receipt['lean'] == '4.37.0' and name + '.olean' in receipt['outputs'], name)
        new[name] = raw
    check(not set(old) & set(new), 'Duplicate local module name')
    return old, new


def prepare(args):
    old, new = local()
    all_local = {**old, **new}
    if args.pure:
        shared = {}
        todo = list(dict.fromkeys(args.pure))
        for name in todo:
            check(name in all_local, f'Not a Mathlib-only selection. External input {name}')
            for d in sorted(imports(all_local[name])):
                if d not in todo:
                    todo.append(d)
        old = {n: v for n, v in old.items() if n in todo}
        new = {n: v for n, v in new.items() if n in todo}
    else:
        shared = upstream(args)
        check(not set(all_local) & set(shared), 'Upstream module collision')
    files = {**shared, **old, **new}
    deps = {n: sorted(imports(v)) for n, v in files.items()}
    order = list(TopologicalSorter(deps).static_order())
    unknown = sorted(set(order) - set(files))
    check(not unknown, f'Unresolved source imports {unknown[:8]}')
    for n in order:
        if n in shared:
            check(set(deps[n]) <= shared.keys(), f'Back edge into Orb at {n}')
        if n in old:
            check(not set(deps[n]) & new.keys(), f'Back edge into replacements at {n}')
        if n in new:
            scope = json_data(B / f'{n}.receipt.json')['scope']
            if scope == 'clean':
                check(not deps[n], f'Unexpected project import in {n}')
            if scope == 'predecessors':
                check(not set(deps[n]) & old.keys(), f'Unexpected client import in {n}')
    print(f'Source plan  {len(shared)} shared + {len(old)} original + {len(new)} new = {len(order)}')
    if args.pure:
        print('Mathlib-only order ', ', '.join(order))
    else:
        expected = set()
        for line in read(B / 'clients-Final/modules.tsv').splitlines():
            expected.add(line.split('\t')[0])
        excluded = {json_data(B / d / 'sealed.json')['totals']['retired']
                    for d in ['refitted', *('step-' + s for s in STAGES[1:])]}
        check(len(excluded) == len(STAGES) and set(order) - excluded == expected, 'Final inventory mismatch')
    return [(n, files[n], 'shared' if n in shared else 'original' if n in old else 'new') for n in order]


def build(args, order):
    packages = base.packages(args.package_root.resolve(strict=True), False)
    out = args.out.resolve()
    out.mkdir(parents=True, exist_ok=bool(getattr(args, 'mounted', False)))
    run_dir = out / 'work' / B.name
    old_dir = out / 'work' / A.name / '.obj'
    new_dir = run_dir / 'private'
    shared_dir = out / 'L37/day19/unified20/lib'
    logs = out / 'logs'
    for folder in [old_dir, new_dir, shared_dir, logs]:
        folder.mkdir(parents=True, exist_ok=bool(getattr(args, 'mounted', False)))
    gate = [sys.executable, '-B', str(args.gate.resolve(strict=True)), 'worker'] if args.gate else []
    version = subprocess.check_output(['lean', '--version'], cwd=args.package_root, text=True)
    check(base.COMPILER in version, 'Compiler pin')
    compiler = Path(subprocess.check_output(['lean', '--print-prefix'], cwd=args.package_root,
                                             text=True).strip()) / 'bin' / ('lean.exe' if os.name == 'nt' else 'lean')
    check(compiler.is_file(), f'No compiler {compiler}')
    libs = [*packages, shared_dir, old_dir, new_dir]
    def run(label, cwd, argv, paths):
        env = dict(os.environ, LEAN_NUM_THREADS='1', LEAN_PATH=os.pathsep.join(map(str, paths)))
        memory = '-M4600' if os.name == 'nt' else ('-M13500' if '-o' in argv else '-M22000')
        cmd = gate + [str(compiler), '-j1', memory, '--tstack=65536', *argv]
        p = subprocess.run(cmd, cwd=cwd, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        log = logs / f'{label}.log'
        log.write_bytes(p.stdout)
        if p.returncode or b'sorryAx' in p.stdout or b"uses 'sorry'" in p.stdout:
            print(p.stdout.decode('utf-8', 'replace')[-4500:], flush=True)
        check(not p.returncode and b'sorryAx' not in p.stdout and b"uses 'sorry'" not in p.stdout,
              f'Lean failed in {label}, see {log}')
        return p.stdout.decode('utf-8-sig').replace('\r\n', '\n')

    from concurrent.futures import ThreadPoolExecutor, wait, FIRST_COMPLETED
    import time
    def compile_one(row):
        n, data, group = row
        start = time.monotonic()
        directory = {'shared': shared_dir, 'original': old_dir, 'new': new_dir, 'comparison': new_dir}[group]
        flags, paths = [], libs
        if group == 'shared':
            flags = ['-DmaxHeartbeats=3600000', '-DmaxRecDepth=4096']
            paths = [*packages, shared_dir]
        elif group == 'original':
            paths = [*packages, shared_dir, old_dir]
        elif group == 'new':
            scope = json_data(B / (n + '.receipt.json'))['scope']
            if scope == 'clean':
                paths = packages
            if scope == 'predecessors':
                paths = [*packages, shared_dir, new_dir]
        src = base.module_path(n)
        dest = src.with_suffix('.olean')
        (directory / src).parent.mkdir(parents=True, exist_ok=True)
        check(not (directory / src).exists() and not (directory / dest).exists(), f'Overwrite {n}')
        (directory / src).write_bytes(data)
        run(n, directory, [*flags, '-o', dest.as_posix(), src.as_posix()], paths)
        return f'{n}\t{group}\t{digest(data)}\t{digest((directory / dest).read_bytes())}\n', time.monotonic()-start

    records = []
    todo = {n: (n, data, group) for n, data, group in order}
    # Dependencies outside this set are checked against the immutable earlier snapshot by Actions.py.
    graph = TopologicalSorter({n: sorted(imports(d) & todo.keys()) for n, d, _ in order})
    graph.prepare()
    jobs = int(getattr(args, 'workers', 1))
    check(1 <= jobs <= 4 and (not gate or jobs == 1), 'Local checks run through one gate')
    pending, active = [], {}
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        while graph.is_active():
            pending.extend(graph.get_ready())
            while pending and len(active) < jobs:
                n = pending.pop(0)
                active[pool.submit(compile_one, todo[n])] = n
            check(active, 'Empty work queue')
            for done in wait(active, return_when=FIRST_COMPLETED).done:
                n = active.pop(done)
                record, elapsed = done.result()
                graph.done(n)
                records.append(record)
                print(f'{len(records)}/{len(order)}  {n}  {elapsed:.1f}s', flush=True)
    (out / 'build.tsv').write_bytes(''.join(sorted(records)).encode())
    if getattr(args, 'compile_only', False):
        return run, libs, packages
    if args.pure:
        print(f'Checked {len(order)} modules from source against the pinned Lean libraries')
        return
    def driver(name, paths):
        src = name + '.lean'
        (run_dir / src).write_bytes((B / src).read_bytes())
        report = run(name, run_dir, [src], paths)
        print(name, report.strip().splitlines()[-1], flush=True)
        return report

    def expected(name, report, prefix):
        found = sorted(line for line in report.splitlines() if line.startswith(prefix))
        saved = sorted(line for line in read(B / f'{name}.log').splitlines() if line.startswith(prefix))
        check(saved and found == saved, f'{name} result differs from receipt')
    (run_dir / 'supported').mkdir()
    baseline = driver('ReplaySupported', libs)
    expected('ReplaySupported', baseline, ('KERNEL_REPLAY ', 'SUPPORTED '))
    for p in (B / 'removed').rglob('*.tsv'):
        if p.name == 'withdrawn.tsv' or (p.parent.name == 'indices' and p.stem in ('local', 'quarantine')):
            dest = run_dir / p.relative_to(B)
            dest.parent.mkdir(exist_ok=True, parents=True)
            dest.write_bytes(p.read_bytes())
    expected('Retained', driver('Retained', packages), 'RETAINED ')
    for key in STAGES:
        name = 'Check' + key
        expected(name, driver(name, [*packages, shared_dir, new_dir]), ('INTERFACES ', 'REPLAYED '))
    for sub in ('clients-Final', 'walk-Final'):
        (run_dir / sub).mkdir()
    expected('ReplayFinal', driver('ReplayFinal', libs), ('KERNEL_REPLAY ', 'CLIENT ', 'REFITTED ', 'RETIRED '))
    expected('WalkFinal', driver('WalkFinal', libs), ('LOCAL_UNION ', 'AUDIT '))
    expected('LibraryFinal', driver('LibraryFinal', packages), ('EXTERNAL_UNION ', 'ALLOWED_AXIOM '))
    verify = target.load('orb_records', HERE / 'Verify.py')
    records_dir = B.name + '/walk-Final/'
    saved = verify.records({records_dir + n for n in ('project.txt', 'outside.txt')})
    for n in ('project.txt', 'outside.txt'):
        check(set(saved[records_dir + n].decode('utf-8-sig').splitlines()) ==
              set(read(run_dir / 'walk-Final' / n).splitlines()), f'Different closure in {n}')
    print('Fresh baseline, isolation, cumulative replay and both dependency walks completed')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--archive', type=Path, default=ROOT / 'standalone/sources.zip')
    parser.add_argument('--openai', type=Path)
    parser.add_argument('--landau', type=Path)
    parser.add_argument('--pure', metavar='MODULE', nargs='+', help='Only the indicated Mathlib-only roots and their imports')
    parser.add_argument('--package-root', type=Path)
    gate = Path.home() / 'ERH-Local/L37/gate19.py'
    parser.add_argument('--gate', type=Path, default=gate if gate.is_file() else None)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument('--plan', action='store_true')
    mode.add_argument('--out', type=Path, help='New output directory, without any existing builds')
    args = parser.parse_args()
    if not args.pure and (not args.openai or not args.landau):
        parser.error('Supply --openai and --landau, or select --pure MODULE...')
    if args.out and not args.package_root:
        parser.error('Fresh compilation requires --package-root')
    plan = prepare(args)
    if args.out:
        build(args, plan)


if __name__ == '__main__':
    main()
