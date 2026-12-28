"""Check the 44 isolated imports and OrbitReciprocity with the shared Lean 4.37 queue.
A receipt binds the source, direct private imports, logs, and every generated object."""
from pathlib import Path
import re,sys,os,subprocess,json,hashlib,time
D=Path(__file__).resolve().parent
O=D/'.obj'
O.mkdir(exist_ok=True)
T=Path.home()/'ERH-Local/L37'
sys.path.insert(0,str(T))
from gate19 import slot
binpath=T/'elan/toolchains/leanprover--lean4---v4.37.0/bin'
lake=T/'stable'
pkgs=json.loads((lake/'lake-manifest.json').read_text(encoding='utf8'))['packages']
lib=T/'day19/unified20/lib'
folders=[lake/'.lake/packages'/p['name']/'.lake/build/lib/lean' for p in pkgs]
paths=[p for p in folders if p.is_dir()]+[lib,O]
env=dict(os.environ,LEAN_PATH=os.pathsep.join(map(str,paths)),PATH=str(binpath)+os.pathsep+os.environ['PATH'])
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest().upper()
def parts(n):
    files=[O/(n+'.olean'+a) for a in ('','.server','.private')]+[O/(n+'.ir')]
    return {p.name:sha(p) for p in files if p.is_file()}
seen={}
def build(n):
    if n in seen:return seen[n]
    if not re.fullmatch(r'Classic\w+',n):raise ValueError(n)
    src=D/(n+'.lean')
    log=D/(n+'.log')
    obj=O/(n+'.olean')
    record=O/(n+'.json')
    inp=[sha(src)]
    deps=re.findall(r'^(?:public )?import (?:all )?(Classic\w+)\s*$',src.read_text(encoding='utf-8-sig'),re.M)
    ok=True
    for dep in deps:
        if not build(dep):ok=False
        else:inp.extend(parts(dep).values())
    if not ok:
        seen[n]=False
        return False
    def receipt():return dict(inputs=','.join(inp),output=sha(obj),parts=parts(n),log=sha(log))
    if log.is_file() and obj.is_file() and record.is_file() and json.loads(record.read_text(encoding='utf-8-sig'))==receipt():
        seen[n]=True
        return True
    print('Checking',n,flush=True)
    with slot('worker'),log.open('wb') as out:
        code=subprocess.run([str(binpath/'lean.exe'),'-j1','-M4600','--tstack=65536','-DmaxHeartbeats=3600000','-o',str(obj.relative_to(D)),src.name],env=env,cwd=D,stdin=subprocess.DEVNULL,stdout=out,stderr=subprocess.STDOUT).returncode
    now=[sha(src)]+[v for dep in deps for v in parts(dep).values()]
    if now!=inp:raise RuntimeError('Source or import changed while building '+n)
    if code or not obj.is_file() or 'sorryAx' in log.read_text(encoding='utf8'):
        print('FAILED',n,code,flush=True)
        seen[n]=False
        return False
    record.write_text(json.dumps(receipt(),indent=2)+'\n',encoding='utf8')
    seen[n]=True
    return True
ok=build('ClassicReciprocity')
print('Classic dependencies checked',sum(seen.values()),'of',len(seen))
if not ok:sys.exit(1)

