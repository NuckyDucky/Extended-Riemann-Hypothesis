"""Search for a later negative projection with directed precision escalation."""
import sys,os,math,time
from concurrent.futures import ProcessPoolExecutor
from pathlib import Path
import numpy as np
from flint import acb,arb,ctx
from interval_replay import arc

def extra(x,y,sign,limit=12288):
    # Reach the last phase that can be reduced reliably, then estimate
    # precision for one more turn. Only interval_replay.arc can accept it.
    bits=192
    for retry in range(4):
        with ctx.workprec(bits):
            K=acb(x,y)*sign
            z=acb(0);L=K
            need=0
            for step in range(160):
                if not z.is_finite():break
                if z.real < -bits-20:
                    if arc(L,step+1,bits):return step+1,bits
                    break
                if z.real > 700:
                    if abs(z.imag).rad()>1:
                        need=bits*2;break
                    s,c=z.imag.sin_cos();h=K.real*c-K.imag*s
                    if h<0 and arc(L,step+2,bits):return step+2,bits
                    if z.real>limit*0.6932:break
                if abs(z.real)>limit or abs(z.imag).rad()>1 or z.real.rad()>1:
                    need=bits*2;break
                if z.real>60:
                    # Absolute phase error can grow by exp(Re z).
                    pred=float(z.real)*1.4427
                    if pred>bits-110:
                        need=max(bits+256,int(pred)+384+6*step)
                        break
                z=K*z.exp()
                K=-K
            if not need or bits==limit or need>limit+4096:break
            bits=min(limit,128*((need+127)//128))
    return 0,0

def block(items):
    rows=[]
    for i,j,x,y,s in items:
        n,bits=extra(x,y,s)
        if n:rows.append((i,j,s,n,bits))
    return rows

def run():
    src=Path(sys.argv[1]);out=Path(sys.argv[2]);out.mkdir(exist_ok=True)
    d=np.load(src);code=d['code'];xs=d['x'];ys=d['y'];ap=d['arc_plus'];am=d['arc_minus']
    # Only try the unresolved direction at each location.
    i,j=np.where((code==-1)|(code==-4))
    vals=np.vstack([np.column_stack((i,j,np.full(len(i),s))) for s in (1,-1)])
    np.random.default_rng(20261215).shuffle(vals)
    start=time.monotonic();total=len(vals);done=0;results=0
    print(f'0/{total} | elapsed 0s | calibrating',flush=True)
    with ProcessPoolExecutor(max_workers=5) as pool:
        for k in range(0,total,8000):
            part=out/f"{k}.npy";idx=vals[k:k+8000]
            if not part.exists():
                work=[(int(i),int(j),float(xs[j]),float(ys[i]),int(s)) for i,j,s in idx]
                rows=[r for group in pool.map(block,[work[l:l+48] for l in range(0,len(work),48)]) for r in group]
                tmp=out/'pending.npy';np.save(tmp,np.asarray(rows,dtype='int32').reshape(-1,5));os.replace(tmp,part)
            done+=len(idx);results+=len(np.load(part));elapsed=time.monotonic()-start
            print(f'{done}/{total} | {results} arcs | {elapsed:.0f}s elapsed | ~{elapsed*(total-done)/done:.0f}s left',flush=True)
if __name__=='__main__':run()
