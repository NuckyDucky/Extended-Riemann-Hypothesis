"""Import closure for the four named hypotheses: which modules have Lean 4.37 objects, which need building."""
import subprocess, sys, json, re
from pathlib import Path
H = Path.home()
REPO = H/'ERH-Local/L37/revision-work'
OAI_SRC = H/'ERH-Local/RESULTS/erh-verification-20261212/external-comparison/original/lean'
LIBS = [Path(__file__).resolve().parent/'lib', H/'ERH-Local/L37/port-source/work', H/'ERH-Local/L37/day19/unified20/lib']
PKG = H/'ERH-Local/L37/stable/.lake/packages'
HASH437 = b'8ace68f13a4e75a6379035dc8cb6366221ca8c1d'
files = subprocess.run(['git','-C',str(REPO),'ls-tree','-r','HEAD','--name-only'],capture_output=True,text=True).stdout.split()
byname = {}
for f in files:
    if f.endswith('.lean') and '/archive/' not in f:
        byname.setdefault(Path(f).stem, []).append(f)
def olean437(mod):
    rel = Path(*mod.split('.')).with_suffix('.olean')
    for L in LIBS:
        p = L/rel
        if p.is_file() and HASH437 in p.read_bytes()[:200]: return str(L.name)
    return None
UP = ('Mathlib','Init','Lean','Std','Batteries','Aesop','Qq','Plausible','ProofWidgets','ImportGraph','LeanSearchClient')
def source(mod):
    if mod.startswith('OAI.'):
        p = OAI_SRC/Path(*mod.split('.')).with_suffix('.lean')
        return ('oai', str(p)) if p.is_file() else (None, None)
    c = byname.get(mod, [])
    pref = [f for f in c if 'comparison/source/' in f or 'prime-pairs/' in f] or c
    return ('repo', pref[0]) if pref else (None, None)
def read(kind, path):
    if kind == 'oai': return Path(path).read_text(encoding='utf-8')
    return subprocess.run(['git','-C',str(REPO),'show','HEAD:'+path],capture_output=True,text=True,encoding='utf-8').stdout
IMP = re.compile(r'^(?:public\s+)?import\s+(?:all\s+)?(\S+)', re.M)
status, order = {}, []
def visit(mod, stack=()):
    if mod in status or mod.startswith(UP): return
    have = olean437(mod)
    if have and mod not in FORCE:
        status[mod] = {'have': have}; return
    kind, path = source(mod)
    status[mod] = {'have': None, 'kind': kind, 'path': path, 'alts': len(byname.get(mod, []))}
    if kind is None: return
    deps = IMP.findall(read(kind, path))
    status[mod]['deps'] = [d for d in deps if not d.startswith(UP)]
    for d in deps: visit(d, stack + (mod,))
    order.append(mod)
roots = sys.argv[1].split(',')
FORCE = set(sys.argv[2].split(',')) if len(sys.argv) > 2 and sys.argv[2] else set()
for r in roots: visit(r)
need = [m for m in order if status[m]['have'] is None]
print('modules visited', len(status), '| have 4.37 object', sum(1 for v in status.values() if v['have']), '| to build', len(need))
for m in need:
    s = status[m]
    print(f"  {m}  [{s['kind']}] {'' if s['kind'] else 'NO SOURCE'} alts={s['alts']}")
json.dump({'order': need, 'status': status}, open('closure-' + roots[0].split('.')[-1] + '.json', 'w'), indent=1)
