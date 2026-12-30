"""Compile one of our own source files as a module into ./lib through the shared gate."""
import json, os, subprocess, sys, shutil
from pathlib import Path
H = Path.home(); L37 = H/'ERH-Local/L37'; LIB = Path(__file__).resolve().parent/'lib'
lean = L37/'elan/toolchains/leanprover--lean4---v4.37.0/bin/lean.exe'
man = json.loads((L37/'stable/lake-manifest.json').read_text())['packages']
pk = [p for p in (L37/'stable/.lake/packages'/m['name']/'.lake/build/lib/lean' for m in man) if p.is_dir()]
env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, [LIB, L37/'day19/unified20/lib', *pk])),
           PATH=str(lean.parent) + os.pathsep + os.environ['PATH'])
src = Path(sys.argv[1]).resolve(); mod = src.stem
shutil.copy2(src, LIB/(mod + '.lean'))
r = subprocess.run([sys.executable, '-B', str(L37/'gate19.py'), 'shared', str(lean), '-j1', '-M4600', '--tstack=65536',
                    '-o', str(LIB/(mod + '.olean')), str(LIB/(mod + '.lean'))], cwd=LIB, env=env,
                   stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
out = r.stdout.decode('utf-8', 'replace').replace(str(H), '~')
sys.stdout.buffer.write(f"{mod} rc={r.returncode}\n{out[-3000:]}\n".encode('utf-8'))
