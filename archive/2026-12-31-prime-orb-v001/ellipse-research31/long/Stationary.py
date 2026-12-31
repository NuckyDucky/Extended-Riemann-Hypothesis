"""Floating-point direct evaluator for Stationary.md at modest empirical heights.
Only the separate comparator reads data through Z. This dense prototype is not
the sparse discrete-state algorithm used in the bit bound."""
import os
for key in ['OMP_NUM_THREADS','OPENBLAS_NUM_THREADS','MKL_NUM_THREADS']:os.environ[key]='1'
import numpy as np
import math, json, hashlib, pathlib, time
from Defect import forms, W, chi

def stationary(short_forms,Z,H,window):
    # The only arithmetic table inputs are the form counts below 2H.
    assert short_forms.shape==(2,2*H)
    b=short_forms.astype(float)
    b[:,::2]-=4*short_forms[:,:H]
    b[:,::4]+=4*short_forms[:,:H//2]
    b*=chi(np.arange(2*H,dtype=float)/H)
    logb=b*np.log(np.maximum(1,np.arange(2*H)))
    # Solve ell*b=b log for base arguments without primality information.
    ell=logb[:,:H+1].copy()
    for i in range(1,H//2+1):
        ell[:,2*i::i]-=ell[:,i:i+1]*b[:,2:H//i+1]
    M=Z//H
    assert M*H==Z
    # Base states n>=M.
    U=np.zeros((2,Z+1),dtype=float)
    for k in range(1,H+1):
        if max(abs(ell[0,k]),abs(ell[1,k]))<1e-16:continue
        if k*M>Z:break
        U[:,M:Z//k+1]+=ell[:,k:k+1]*window[M*k:Z+1:k]
    # Top states n<M. A nonzero source term is required only at x<8H.
    Uhom=U.copy()
    for n in reversed(range(1,M)):
        end=min(Z//n+1,2*H)
        cutoff=window[n:end*n:n]
        G=(logb[:,1:end]*cutoff).sum(axis=1)
        U[:,n]=G-(b[:,2:end]*U[:,2*n:end*n:n]).sum(axis=1)
        Uhom[:,n]=-(b[:,2:end]*Uhom[:,2*n:end*n:n]).sum(axis=1)
    return U[:,1]/Z,Uhom[:,1]/Z

def comparator(Z,window):
    # Independent prime-power sum on the entire range.
    arr=forms(Z)
    primes=np.ones(Z+1,dtype=bool)
    primes[:2]=False
    for p in range(2,math.isqrt(Z)+1):
        if primes[p]:primes[p*p::p]=False
    ps=np.where(primes)[0]
    out=(arr[:,ps]*np.log(ps)*window[ps]).sum(axis=1)
    for p in ps:
        if p*p>Z:break
        n=p*p
        while n<=Z:
            out+=(arr[:,n]-(arr[0,p]-1)*arr[:,n//(p*p)])*math.log(p)*window[n]
            n*=p
    # Compare the individual rows to lambda-flat, which includes the
    # common dyadic subtraction that disappears from the difference.
    n=2
    while n<=Z:
        out-=2*n*math.log(2)*window[n]
        n*=2
    return out/Z

def run(H,ratio):
    Z=ratio*H
    norm=np.mean(W((np.arange(2**18)+.5)/2**18))
    window=W(np.arange(Z+1)/Z)/norm
    start=time.perf_counter()
    stat,hom=stationary(forms(2*H-1),Z,H,window)
    elapsed=time.perf_counter()-start
    direct=comparator(Z,window)
    def coupled(vals):return float(vals[0]-vals[1]-1)
    return dict(Z=Z,H=H,true_normalized=coupled(direct),stationary=coupled(stat),
        homogeneous=coupled(hom),max_row_error=float(np.max(abs(stat-direct))),
        abs_coupled_error=abs(coupled(stat)-coupled(direct)),
        homogeneous_abs_coupled_error=abs(coupled(hom)-coupled(direct)),
        prototype_seconds_excluding_comparator=elapsed)
if __name__=='__main__':
    data=[run(2**k,32) for k in range(9,17)]
    print(json.dumps(dict(sha256=hashlib.sha256(pathlib.Path(__file__).read_bytes()).hexdigest(),
        results=data,scope='Binary64, fixed Gevrey-2 bump normalized by midpoint. H chosen empirically. Evaluator requires only 2H−1 forms, independent comparator uses primality and forms to Z. Dense prototype, no asymptotic benchmark.'),indent=2))
