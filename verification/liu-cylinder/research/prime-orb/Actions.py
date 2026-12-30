"""Compile the fixed source closure in stages on GitHub-hosted runners.

The caches hold compiler outputs. Check the pinned sources and all file
digests before use. The proof check starts with a fresh upstream kernel.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import Replay as r
import WidthCase
import EnergyCase
from Comparison import ledger, registered, replay

check = r.check
stages = ['first', 'shared', 'local']


def digest(path):
    with path.open('rb') as f:
        return hashlib.file_digest(f, 'sha256').hexdigest()


def chosen(order, stage):
    shared = [t for t in order if t[2] == 'shared']
    check(len(shared) == 2411, 'Wrong shared closure')
    return {'first': shared[:1200], 'shared': shared, 'local': order}[stage]


def cache_key(order, stage):
    h = hashlib.sha256()
    for file in ['lean-toolchain', 'lake-manifest.json', 'lakefile.toml','verification/lean437/check.py']:
        h.update(digest(r.ROOT / file).encode())
    h.update(b'orb-linux-x86_64-437-j1-v1\0')
    for n, data, group in chosen(order, stage):
        h.update((group+'\0'+n+'\0'+r.digest(data)+'\0').encode())
    return 'prime-orb-' + stage + '-' + h.hexdigest()


def snapshot(order, out, stage, writing):
    dest = out / 'rows' / (stage + '.json')
    folder = out / ('work' if stage == 'local' else 'L37/day19/unified20/lib')
    items = chosen(order, stage)
    if stage == 'local':
        items = [e for e in items if e[2] != 'shared']
    paths = {'shared': folder, 'original': folder / r.A.name / '.obj',
             'new': folder / r.B.name / 'private'}
    known = {}
    for n, data, group in items:
        src = paths[group] / r.base.module_path(n)
        check(src.is_file() and src.read_bytes() == data and src.with_suffix('.olean').is_file(),
              f'Source or object mismatch {n}')
        known[src.with_suffix('').relative_to(folder).as_posix()] = n
    records = {}
    for p in sorted(folder.rglob('*')):
        check(not p.is_symlink(), 'Unexpected symlink')
        if p.is_dir():
            continue
        rel = p.relative_to(folder).as_posix()
        match = re.fullmatch(r'(.+?)\.(lean|olean(?:\.private|\.server|\.ir)?|ir(?:\.sig)?|ilean)', rel)
        check(p.is_file() and match and match.group(1) in known, f'Unexpected cached output {rel}')
        records[rel] = digest(p)
    manifest = {'key': cache_key(order, stage), 'files': records}
    if writing:
        dest.parent.mkdir(exist_ok=True, parents=True)
        dest.write_text(json.dumps(manifest, sort_keys=True, indent=1)+'\n')
    else:
        check(json.loads(dest.read_text()) == manifest, f'Invalid snapshot {stage}')
    print('Sealed' if writing else 'Rechecked', stage, len(items), 'modules,', len(records), 'files', flush=True)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('task', choices=['keys','packages','first','shared','local','check','extras'])
    ap.add_argument('--openai', type=Path, required=True)
    ap.add_argument('--landau', type=Path, required=True)
    ap.add_argument('--work', type=Path, required=True)
    ap.add_argument('--workers', type=int, default=2)
    args = ap.parse_args()
    work = args.work.resolve()
    out = work / 'build'
    args.out, args.package_root = out, work/'packages'
    args.archive = r.ROOT / 'standalone/sources.zip'
    args.pure, args.gate, args.mounted, args.compile_only = None, None, True, True
    if args.task != 'keys':
        check(sys.platform == 'linux' and os.environ.get('GITHUB_ACTIONS') == 'true'
              and work.parent == Path(os.environ['RUNNER_TEMP']).resolve(),
              'Use Replay.py on a workstation')
    if args.task == 'packages':
        r.base.packages(args.package_root, True)
        return
    registry = ledger(args.openai)
    plan = r.prepare(args)
    roots = {p.stem: p.read_bytes() for p in (HERE/'comparison').glob('*.lean')}
    WidthCase.attach(roots, registry)
    EnergyCase.attach(roots, registry)
    existing = {n for n, _, _ in plan}
    overlap = sorted(roots.keys() & existing)
    check(roots and not overlap, f'Conflicting comparison module names {overlap}')
    graph = {n: sorted(r.imports(d) - existing) for n, d in roots.items()}
    order = list(r.TopologicalSorter(graph).static_order())
    check(set(order) == set(roots), f'Unknown comparison inputs {sorted(set(order)-set(roots))}')
    if args.task == 'keys':
        for stage in stages:
            key = cache_key(plan, stage)
            print(key)
            if os.environ.get('GITHUB_OUTPUT'):
                with open(os.environ['GITHUB_OUTPUT'],'a') as f:
                    print(stage+'='+key, file=f)
        return
    if args.task in stages:
        j = stages.index(args.task)
        current = chosen(plan, args.task)
        if j:
            prev = stages[j-1]
            snapshot(plan, out, prev, False)
            built = {n for n, _, _ in chosen(plan, prev)}
            current = [row for row in current if row[0] not in built]
        r.build(args, current)
        snapshot(plan, out, args.task, True)
        (out/'build.tsv').rename(out/(args.task+'.tsv'))
        return
    snapshot(plan, out, 'shared', False)
    snapshot(plan, out, 'local', False)
    if args.task == 'check':
        args.compile_only = False
        r.build(args, [])
        return
    env = r.build(args, [(n, roots[n], 'comparison') for n in order])
    for n in order:
        registered(registry, r.read(out/'logs'/(n+'.log')), n)
        print(n, len(registry[n]), 'axiom reports matched',flush=True)
    WidthCase.walk(*env[:2])
    EnergyCase.walk(*env[:2])
    replay(args, order, registry, *env)
    WidthCase.check_export(out)
    EnergyCase.check_export(out)


if __name__ == '__main__':
    main()
