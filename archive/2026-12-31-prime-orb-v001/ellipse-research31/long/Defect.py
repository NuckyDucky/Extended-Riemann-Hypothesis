"""Independent binary64 omitted-row diagnostic for Finite.md with genuine logs.
Collapse a*Λ=a log before subtracting the low-n corrections. No DP timing claim."""
import os
for key in ['OMP_NUM_THREADS','OPENBLAS_NUM_THREADS','MKL_NUM_THREADS']:os.environ[key]='1'
import numpy as np
import math, json, hashlib, pathlib, time
from VerifyDelay import inverse, sieve

def forms(n):
    r=math.isqrt(2*n)
    x=np.arange(-r,r+1,dtype=np.int64)
    A=np.zeros(n+1,dtype=np.int16)
    B=np.zeros(n+1,dtype=np.int16)
    for y in range(math.isqrt(8*n//23)+1):
        for count,m in [(A,x*x+x*y+6*y*y),(B,2*x*x+x*y+3*y*y)]:
            mask=(m>0)&(m<=n)
            np.add.at(count,m[mask],2 if y else 1)
    signed=(A-B)//2
    mass=(A+2*B)//2
    return np.stack([mass,signed])

def W(x):
    t=x*2-.5
    out=np.zeros_like(x)
    ok=(t>0)&(t<1)
    out[ok]=np.exp(4-1/t[ok]-1/(1-t[ok]))
    return out

def chi(x):
    out=np.zeros_like(x)
    out[x<=1]=1
    ok=(x>1)&(x<2)
    with np.errstate(over='ignore'):
        out[ok]=1/(1+np.exp(-1/(x[ok]-1)+1/(2-x[ok])))
    return out

def chunks(limit):
    for a in range(1,int(limit)+1,32768):
        yield np.arange(a,min(a+32768,int(limit)+1))

def main():
    start=time.perf_counter()
    maxH=2**18
    ratio=32
    norm=np.mean(W((np.arange(2**18)+.5)/2**18))
    ar=forms(maxH*8)
    inv=np.array([inverse([int(y) for y in row[:ratio+1]]) for row in ar])
    fact=sieve(ratio)
    lam=np.zeros((2,ratio+1),dtype=np.float64)
    for n in range(2,ratio+1):
        if len(fact[n])!=1:continue
        p,k=next(iter(fact[n].items()))
        lam[:,n]=(ar[:,n]-(ar[0,p]-1)*(ar[:,n//(p*p)] if k>=2 else 0))*math.log(p)
    def run(H,ratio):
        assert H>=ratio
        Z=H*ratio
        errs=[]
        for level in range(int(math.log2(ratio))):
            X=Z//(2**level)
            rs=[]
            for d in range(1,X//H+1):
                if not inv[:,d].any():continue
                for j,c in enumerate([1,-2,1]):
                    y=X/(d*2**j)
                    totals=[]
                    for idx in chunks(y):
                        totals.append((ar[:,idx]*(np.log(idx)*W(idx/y))).sum(axis=1))
                    for n in range(2,int(X/(H*d))+1):
                        if not lam[:,n].any():continue
                        for idx in chunks(y/n):
                            f=(1-chi((2**j)*idx/H))*W(n*idx/y)
                            totals.append(-lam[:,n]*(ar[:,idx]*f).sum(axis=1))
                    rs.append(c*inv[:,d]*np.sum(totals,axis=0)/(d*y*norm))
            errs.append((level+1)*np.sum(rs,axis=0))
        total=np.sum(errs,axis=0)
        return dict(H=H,Z=Z,row_defects=list(total),abs_normalized_coupled_defect=abs(total[0]-total[1]))
    match=run(4096,32)
    cmp=json.loads(pathlib.Path(__file__).with_name('Experiment.json').read_text(encoding='utf-8'))['results'][-1]
    assert abs(match['abs_normalized_coupled_defect']-cmp['abs_normalized_error'])<1e-10
    print(json.dumps(dict(sha256=hashlib.sha256(pathlib.Path(__file__).read_bytes()).hexdigest(),
        scope='Genuine ellipse and prime logs. Binary64 omitted-row evaluation from a*Λ=a log. The direct diagnostic uses full data through Z, not a runtime test of the DP. Z=8H, fixed Gevrey-2 bump, empirical H.',
        matched_Experiment=match,results=[run(2**k,8) for k in range(9,19)],
        ratio32=[run(2**k,32) for k in range(13,17)],seconds=time.perf_counter()-start),indent=2))
if __name__=='__main__':main()
