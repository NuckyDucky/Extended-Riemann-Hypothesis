"""Trace declaration use in compiled Lean proofs. This is not kernel replay."""
import argparse
from bisect import bisect_right
from collections import Counter
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

BASE = Path(__file__).resolve().parent
CROSS = BASE.parent
OAI = 'OAI.NumberTheory.ExtendedRiemannHypothesis'
FP = 'FieldTarget.PrimePairs'
STANDARD = {'propext', 'Classical.choice', 'Quot.sound'}
FORBIDDEN = {
    f'{OAI}.critical_line_of_comparison', f'{OAI}.Primes.primeTarget',
    f'{OAI}.dedekindZeta_criticalLine', f'{OAI}.riemannHypothesis',
    f'{OAI}.exists_heckeLFunction', f'{OAI}.exists_artinLFunction',
    'OAI.NumberTheory.ERH.extended_riemann_hypothesis',
    'OAI.NumberTheory.GRH.generalized_riemann_hypothesis',
    'sorryAx', 'Lean.ofReduceBool', 'Lean.ofReduceNat',
}
WATCH = {
    f'{FP}.CommutatorSelect.excess_in_commutator', f'{FP}.CommutatorSelect.excess_of_zero',
    f'{FP}.residue_full_field', f'{FP}.residue_abelian_base',
    f'{FP}.PositiveSelection.choose_positive_coefficient', f'{FP}.PositiveSelection.pack',
    f'{FP}.PositiveSelection.selects', f'{OAI}.Primes.selects',
    f'{OAI}.Primes.frobAnalytic', f'{OAI}.Primes.chebotarev',
    f'{OAI}.Primes.existsContinuation', f'{OAI}.existsContinuation',
    'FieldTarget.dedekindZetaRH_iff_strip',
}
VALID = re.compile(r"[A-Za-z_][A-Za-z_0-9']*(?:\.[A-Za-z_][A-Za-z_0-9']*)*")


def digest(path):
    with path.open('rb') as stream:
        return hashlib.file_digest(stream, 'sha256').hexdigest()


def paths(args):
    if args.lean_path:
        return args.lean or 'lean', [Path(s).resolve() for s in args.lean_path.split(os.pathsep) if s]
    # Mirror check_cross.py without importing it or writing to its __pycache__.
    results = CROSS.parents[2]
    roots = (results / 'prime-pairs-full-20261211-220110-706145/import-roots.txt').read_text(
        encoding='utf8').splitlines()
    lean = args.lean or str(Path(roots[-1]).parents[1] / 'bin/lean.exe')
    return lean, [CROSS, CROSS.parents[1] / 'external-comparison/lib', CROSS.parent,
                  CROSS.parent / 'suppliers', CROSS.parents[1] / 'prime-matrix',
                  *map(Path, roots), results / 'cylinder-euler-inversion-20261212/ci-supplier-replay/objects']


def module_hashes(modules, roots):
    result = {}
    for module in sorted(set(modules)):
        relative = Path(*module.split('.')).with_suffix('.olean')
        root = next((p for p in roots if (p / relative).is_file()), None)
        if root is None:
            raise ValueError(f'No object under specified import roots for {module}')
        obj = root / relative
        files = [obj, Path(str(obj) + '.private'), Path(str(obj) + '.server')]
        result[module] = {p.name: digest(p) for p in files if p.is_file()}
    return result


def forbidden(name, module, deny):
    return (name in deny or module.startswith(OAI + '.Main.') or module in {f'{OAI}.Main', f'{OAI}.Primes.Theorem'}
            or 'FormalConjectures' in module.split('.') or 'FormalConjectures' in name.split('.')
            or 'native_decide' in name or 'nativeDecide' in name)


def analyze(path, target, watch, deny):
    # The last field records the cumulative BFS queue length after visiting
    # the current node. Nodes first enqueued at that step have it as parent.
    names, ends = [], []
    axes, flags, modules, matches = set(), {}, Counter(), {}
    with path.open(encoding='utf8') as stream:
        expected = set(json.loads(next(stream)))
        total = 1
        for line in stream:
            name, mod, kind, size = json.loads(line)
            size = int(size)
            i = len(names)
            if i >= total or size < total or not mod:
                raise ValueError(f'Corrupt traversal at {i}')
            names.append(name)
            ends.append(size)
            total = size
            modules[mod] += 1
            if name in watch:
                matches[name] = (i, mod)
            if kind == 'axiom':
                axes.add(name)
            if (kind == 'axiom' and name not in STANDARD) or kind in {'unsafe', 'partial'} or forbidden(name, mod, deny):
                flags[name] = (i, mod, kind)
    if len(names) != total or names[0] != target:
        raise ValueError(f'Incomplete or wrong traversal for {target}')

    def chain(i):
        path = [names[i]]
        while i:
            i = bisect_right(ends, i)
            path.append(names[i])
        return path[::-1]

    return dict(target=target, rootModule=next(iter(modules)), closureSha256=digest(path),
                declarationCount=total, dependencyCount=total - 1, directDependencies=names[1:ends[0]],
                moduleCount=len(modules), modules=dict(sorted(modules.items())),
                collectAxioms=sorted(expected), tracedAxioms=sorted(axes),
                status='PASS' if not flags and axes == expected and axes <= STANDARD else 'FAIL',
                violations=[dict(name=n, module=m, kind=k, path=chain(i))
                            for n, (i, m, k) in flags.items()],
                watched={n: (dict(used=matches[n][0] != 0, module=matches[n][1],
                                  isRoot=matches[n][0] == 0, path=chain(matches[n][0]))
                             if n in matches else dict(used=False)) for n in sorted(watch)})


def write(path, obj):
    path.write_text(json.dumps(obj, ensure_ascii=False, indent=2) + '\n', encoding='utf8', newline='\n')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for key in ('module', 'target', 'watch', 'forbid'):
        parser.add_argument('--' + key, nargs='+', action='extend', default=[],
                            required=key in ('module', 'target'))
    parser.add_argument('--lean')
    parser.add_argument('--lean-path', help='Override local check_cross roots using the OS path separator')
    parser.add_argument('--label', default='dependencies')
    parser.add_argument('--positive-control', help='Require this additional forbidden dependency to be detected')
    args = parser.parse_args()
    if not VALID.fullmatch(args.label) or not all(VALID.fullmatch(x) for x in args.module + args.target):
        parser.error('Use simple dotted module and theorem identifiers')
    lean, roots = paths(args)
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, roots)), AUDIT_NAMES=','.join(args.target))
    source = ''.join(f'import {m}\n' for m in args.module) + (BASE / 'Trace.lean').read_text(encoding='utf8')
    deny = FORBIDDEN | set(args.forbid)
    watch = WATCH | deny | set(args.watch)
    if args.positive_control:
        watch.add(args.positive_control)
    report = dict(scope=__doc__, modules=module_hashes(args.module, roots),
                  compiler=subprocess.check_output([lean, '--version'], env=env, text=True).strip(),
                  scriptSha256=digest(Path(__file__)), templateSha256=digest(BASE / 'Trace.lean'),
                  denyNames=sorted(deny), targets=[], status='INCOMPLETE')
    dest = BASE / (args.label + '.json')
    write(dest, report)
    with tempfile.TemporaryDirectory(dir=BASE) as tmp:
        folder = Path(tmp)
        driver = folder / 'Audit.lean'
        driver.write_text(source, encoding='utf8', newline='\n')
        report['driverSha256'] = digest(driver)
        log = BASE / (args.label + '.log')
        with log.open('wb') as stream:
            subprocess.run([lean, '-j1', '--tstack=65536', '-DwarningAsError=true',
                            driver.name], cwd=folder, env=env, stdout=stream, stderr=subprocess.STDOUT, check=True)
        report['logSha256'] = digest(log)
        control_hits = []
        for i, target in enumerate(args.target):
            path = folder / f'closure-{i}.ndjson'
            item = analyze(path, target, watch, deny)
            report['targets'].append(item)
            if args.positive_control:
                control = analyze(path, target, watch, deny | {args.positive_control})
                control_hits.extend(v for v in control['violations'] if v['name'] == args.positive_control
                                    and len(v['path']) > 1 and control['status'] == 'FAIL')
            print(target, item['status'], item['declarationCount'], item['moduleCount'], item['tracedAxioms'])
        if args.positive_control:
            report['positiveControl'] = dict(extraForbidden=args.positive_control, detected=bool(control_hits),
                                             hits=control_hits)
            if not control_hits or args.positive_control in deny:
                raise RuntimeError('Positive control must be a reachable additional dependency')
    if report['modules'] != module_hashes(args.module, roots):
        raise ValueError('Root modules changed during audit')
    report['status'] = 'PASS' if all(t['status'] == 'PASS' for t in report['targets']) else 'FAIL'
    write(dest, report)
    return int(report['status'] != 'PASS')


if __name__ == '__main__':
    sys.exit(main())
