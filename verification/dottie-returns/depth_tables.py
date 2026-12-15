"""Merge independently verified directions. Work from the directory of search shards."""
import base64, math, struct, sys, time
from pathlib import Path
import numpy as np
from concurrent.futures import ProcessPoolExecutor
from flint import ctx, acb
from interval_replay import SITE, xs, ys, arc
from deeper import stack

RECORD = struct.Struct('<8hIh')

def joined(a,b):
    if min(a,b)<=0: return 0
    if a%2 and b%2: return a if a==b else a+b
    if a%2==b%2==0: return math.lcm(a,b)
    r,k=(a,b) if b%2 else (b,a)
    return r//2 if 2*(k%r)==r else r

def common(work):
    i,j,a,b,bits,old,preferred=work
    for prec in sorted({bits,max(bits,1152),max(bits,4096),max(bits,24576)}):
        with ctx.workprec(prec):
            L=acb(float(xs[j]),float(ys[i]))
            if arc(L,a,prec) and arc(-L,b,prec):
                return (i,j,0,a,0,0,b,prec,joined(a,b),old)
    if old==-7 or j==0: return None
    return (i,j,0,a if preferred==1 else 0,0,0,b if preferred==-1 else 0,bits,0,old)

def main():
    start=time.monotonic()
    src=np.load(sys.argv[1])
    assert np.array_equal(src['x'],xs) and np.array_equal(src['y'],ys)
    code,ap,am=(src[k] for k in ('code','arc_plus','arc_minus'))
    disks={}
    for i,j,s,r,n,t,c,b,p,old in map(lambda x:map(int,x),stack('runs')):
        assert code[i,j]==old and (c<=0 or b>0)
        disks.setdefault((i,j),{})[s]=(r,n,t,max(c,0),b)
    caps={}
    for i,j,s,n,bits in map(lambda x:map(int,x),np.vstack([stack('extra'),stack('deep')])):
        assert s not in caps.get((i,j),{}) and s not in disks.get((i,j),{})
        caps.setdefault((i,j),{})[s]=(n,bits)
    rows=[]; tasks=[]
    for (i,j),d in disks.items():
        old=int(code[i,j])
        if len(d)==2:
            r,n,t,c,b=d[1];q,m,u,e,f=d[-1]
            assert r==q and r%4==0 and not c and not e
            rows.append((i,j,2,r,n,t,m,u,r,old))
            continue
        s,(r,n,t,c,b)=next(iter(d.items()))
        if (i,j) in caps:
            assert not c
            c,b=caps.pop((i,j))[-s]
        rows.append((i,j,s,r,n,t,c,b,joined(r,c),old))
    for (i,j),d in caps.items():
        old=int(code[i,j]); a,ba=d.get(1,(max(int(ap[i,j]),0),0))
        b,bb=d.get(-1,(max(int(am[i,j]),0),0))
        if a and b:
            tasks.append((i,j,a,b,max(ba,bb),old,1 if ba>=bb else -1))
        elif j and old!=-7:
            rows.append((i,j,0,a,0,0,b,max(ba,bb),0,old))
    print(f'Checking {len(tasks)} common cap sizes | ~1 minute',flush=True)
    with ProcessPoolExecutor(8) as pool:
        for k,row in enumerate(pool.map(common,tasks,chunksize=20),1):
            if row:rows.append(row)
            if k%2000==0:
                t=time.monotonic()-start
                print(f'{k}/{len(tasks)} | elapsed {t:.1f}s | ETA {t*(len(tasks)-k)/k:.1f}s',flush=True)
    binary=b''.join(RECORD.pack(*row) for row in sorted(rows))
    destination=Path(sys.argv[2]) if len(sys.argv)>2 else SITE
    (destination/'depth.js').write_bytes(b"const depthData='"+base64.b64encode(binary)+b"';\n")
    print(len(rows),'records',len(binary),'bytes',round(time.monotonic()-start,1),'s')
if __name__=='__main__':main()
