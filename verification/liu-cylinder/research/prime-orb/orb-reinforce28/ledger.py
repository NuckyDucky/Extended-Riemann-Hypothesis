from pathlib import Path
from collections import defaultdict, Counter, deque
import os,re,sys,json,hashlib,subprocess
BASE=Path(__file__).resolve().parent
ROOT=BASE.parents[1]
SRC=BASE.parent/'orb-arithmetic27'
OBJ=SRC/'.obj'
LIB=ROOT/'L37/day19/unified20/lib'
RATE=SRC/'rate'
SUP=BASE/'supported'
def text(p):return p.read_text(encoding='utf-8-sig')
def sha(p):
    h=hashlib.sha256()
    with p.open('rb') as f:
        while block:=f.read(262144):h.update(block)
    return h.hexdigest()
def check(ok,*args):
    if not ok:raise ValueError(' '.join(map(str,args)))
def rows(f):
    with f.open(encoding='utf-8-sig') as fp:
        return [s.rstrip('\r\n').split('\t') for s in fp]
def emit(p,s):
    p.parent.mkdir(parents=True,exist_ok=True)
    if p.is_file() and text(p)==s:return
    if p.exists() and p.stat().st_nlink>1:raise RuntimeError(f'Shared output {p}')
    p.write_text(s,encoding='utf-8',newline='\n')
def table(p,x):
    emit(p,''.join('\t'.join(map(str,row))+'\n' for row in x))
def save(p,d):emit(p,json.dumps(d,ensure_ascii=False,indent=2,sort_keys=True)+'\n')
def read(p):return json.loads(text(p))
def modules():
    local={p.stem:p for p in SRC.glob('*.lean') if not p.stem.startswith('Replay')}
    return local
def imported(p):
    return re.findall(r'^(?:public )?(?:meta )?import (?:all )?([.\w]+)\s*$',text(p),re.M)
def source_pin():
    """Only successful receipts with matching inputs, outputs, and logs are admitted."""
    local=modules()
    data={}
    logs=[]
    axioms={'propext','Classical.choice','Quot.sound'}
    classic={row[0] for row in rows(SRC/'classical/sources.tsv')}
    deps={}
    for m,p in sorted(local.items()):
        if not re.fullmatch('[a-zA-Z][a-zA-Z0-9]*',m):raise ValueError(m)
        rec=OBJ/(m+'.json')
        r=read(rec)
        log=p.with_suffix('.log')
        def partids(name):
            if name not in classic:return [name+'.olean']
            return [name+'.olean']+([] if name=='ClassicReciprocity' else [name+'.olean.server',name+'.olean.private',name+'.ir'])
        deps[m]=[u for u in imported(p) if u in local]
        parts={n:sha(OBJ/n) for n in partids(m)}
        check(r['output'].lower()==parts[m+'.olean'] and r['log'].lower()==sha(log),m,'output/log mismatch')
        if m in classic:
            check(parts=={n:s.lower() for n,s in r['parts'].items()},m,'bad Classic parts')
        lg=text(log)
        check(not re.search(r'error:|error\(|sorryAx|failed to|uncaught exception|declaration uses .sorry.',lg),m,'diagnostic')
        check(m in classic or 'warning:' not in lg,m,'warning')
        matches=re.findall(r"'([^']+)' (?:depends on axioms: \[([^]]*)\]|does not depend on any axioms)",lg)
        check(len(matches) or m in classic,m,'missing axiom report')
        for n,ax in matches:
            ax=' '.join(ax.split())
            check(set(filter(None,ax.split(', ')))<=axioms,n,ax)
            logs.append((m,n,ax))
        data[m]={'source':sha(p),'receipt':sha(rec),'log':sha(log),'outputs':parts}
    for m,p in local.items():
        r=read(OBJ/(m+'.json'))
        inputs=[data[m]['source']]+[h for dep in deps[m] for h in data[dep]['outputs'].values()]
        check(r['inputs'].lower()==','.join(inputs),m,'import mismatch')
    roots=sorted(set(local)-{z for lst in deps.values() for z in lst})
    roots.remove('RateIndex')
    roots.insert(0,'RateIndex')
    return data,roots,logs
