"""Compile missing modules for Lean 4.37 into ./lib, one Lean job at a time through the shared gate.
Sources: our modules from revision-work HEAD; OpenAI modules from the original upstream revision 0a7d702.
Nothing is written outside this folder."""
import json, subprocess, sys, os, time, hashlib
from pathlib import Path
H = Path.home(); HERE = Path(__file__).resolve().parent
L37 = H/'ERH-Local/L37'; REPO = L37/'revision-work'
LIB = HERE/'lib'; LOGS = HERE/'logs'; LIB.mkdir(exist_ok=True); LOGS.mkdir(exist_ok=True)
lean = L37/'elan/toolchains/leanprover--lean4---v4.37.0/bin/lean.exe'
man = json.loads((L37/'stable/lake-manifest.json').read_text())['packages']
pk = [L37/'stable/.lake/packages'/p['name']/'.lake/build/lib/lean' for p in man]
pk = [p for p in pk if p.is_dir()]
env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, [LIB, L37/'day19/unified20/lib', *pk])),
           PATH=str(lean.parent) + os.pathsep + os.environ['PATH'])
order, status = [], {}
for j in sys.argv[1].split(','):
    d = json.load(open(j))
    status.update(d['status'])
    order += [m for m in d['order'] if m not in order]
only = set(sys.argv[2].split(',')) if len(sys.argv) > 2 else None
for m in order:
    if only and m not in only: continue
    s = status[m]; rel = Path(*m.split('.'))
    obj = LIB/rel.with_suffix('.olean')
    if obj.is_file(): print('skip (built)', m, flush=True); continue
    patch = HERE/'patches'/(m + '.lean')
    if patch.is_file(): data = patch.read_bytes()
    elif s['kind'] == 'oai': data = Path(s['path']).read_bytes()
    else: data = subprocess.run(['git','-C',str(REPO),'show','HEAD:'+s['path']],capture_output=True).stdout
    src = LIB/rel.with_suffix('.lean'); src.parent.mkdir(parents=True, exist_ok=True); src.write_bytes(data)
    t = time.monotonic()
    r = subprocess.run([sys.executable, '-B', str(L37/'gate19.py'), 'shared', str(lean), '-j1', '-M4600',
                        '--tstack=65536', '-DmaxHeartbeats=3600000', '-o', str(obj), str(src)],
                       cwd=LIB, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    out = r.stdout.decode('utf-8', 'replace'); (LOGS/(m + '.log')).write_text(out, encoding='utf-8')
    bad = r.returncode or 'sorryAx' in out or "declaration uses 'sorry'" in out
    print(f"{'FAILED' if bad else 'ok'} {m} {time.monotonic()-t:.0f}s sha={hashlib.sha256(data).hexdigest()[:12]}", flush=True)
    if bad:
        for f in obj.parent.glob(obj.name + '*'): f.unlink()
        sys.stdout.buffer.write(out[-2500:].encode('utf-8')); sys.exit(1)
print('all built', flush=True)
