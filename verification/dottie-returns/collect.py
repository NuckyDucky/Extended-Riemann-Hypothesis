from concurrent.futures import ProcessPoolExecutor
from pathlib import Path
import os,sys,time,math
import numpy as np
from flint import ctx,acb
from slowclock import regular
from interval_replay import arc

def block(items):
    rows=[]
    for i,j,x,y,a,b,old in items:
        for sign,known,other in ((1,a,b),(-1,b,a)):
            if known>0:continue
            r,n,t=regular(x,y,sign)
            if not r:continue
            bits=period=0
            if other>0:
                for prec in (192,1152,4096):
                    with ctx.workprec(prec):
                        if arc(-sign*acb(x,y),other,prec):
                            bits=prec;break
                if bits:
                    period=(r//2 if 2*(other%r)==r else r) if other%2 else math.lcm(r,other)
            rows.append((i,j,sign,r,n,t,other,bits,period,old))
    return rows

def run():
    src=Path(sys.argv[1]);out=Path(sys.argv[2]);out.mkdir(exist_ok=True)
    d=np.load(src);code=d['code'];xs=d['x'];ys=d['y'];ap=d['arc_plus'];am=d['arc_minus']
    ids=np.flatnonzero(np.isin(code,[-7,-1,-4]))
    np.random.default_rng(20261215).shuffle(ids)
    start=time.monotonic();total=len(ids);done=0;results=0
    print(f'0/{total} · elapsed 0s · rough ETA 2–4 min',flush=True)
    with ProcessPoolExecutor(max_workers=10) as pool:
        for k in range(0,total,10000):
            part=out/f"{k}.npy";idx=ids[k:k+10000]
            if not part.exists():
                work=[(int(i),int(j),float(xs[j]),float(ys[i]),int(ap[i,j]),int(am[i,j]),int(code[i,j])) for i,j in zip(*np.unravel_index(idx,code.shape))]
                rows=[r for group in pool.map(block,[work[l:l+64] for l in range(0,len(work),64)]) for r in group]
                tmp=out/'pending.npy';np.save(tmp,np.asarray(rows,dtype='int32').reshape(-1,10));os.replace(tmp,part)
            done+=len(idx);results+=len(np.load(part));elapsed=time.monotonic()-start
            print(f'{done}/{total} | {results} disks | {elapsed:.0f}s elapsed | ~{elapsed*(total-done)/done:.0f}s left',flush=True)
if __name__=='__main__':run()
