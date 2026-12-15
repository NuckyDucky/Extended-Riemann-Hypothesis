"""Dottie Spire gap recovery. Applies only to the binary64 ordered cap."""
from concurrent.futures import CancelledError
from functools import lru_cache
import numpy as np
import gpu_engine

# Exponents are p and q with P=exp(p), Q=exp(q). If the projected real
# part is safely negative and the radius overflows, the NEXT exponential
# is below the underflow threshold. Its imaginary part is immaterial.
VERIFY=r"""
struct Z { double a,b; };
struct S { Z p,q; };
__device__ bool step(Z a,Z L,Z &o) {
    if(a.a < -745.) {o={0,0};return true;}
    if(fabs(a.b)>1e6)return false;
    double c,s;sincos(a.b,&s,&c);
    double h=L.a*c-L.b*s;
    if(a.a>700.){
        if(h >= -1e-5*(fabs(L.a)+fabs(L.b)) || h>=-1e-290)return false;
        o={-1e300,0};return true;
    }
    double r=exp(a.a);
    o={h*r,(L.a*s+L.b*c)*r};
    return isfinite(o.a)&&isfinite(o.b);
}
__device__ bool advance(S &st,Z L){
    S t;
    if(!step(st.q,L,t.p)||!step(st.p,{-L.a,-L.b},t.q))return false;
    st=t;return true;
}
__device__ double err(Z a,Z b){
    if(a.a < -745. && b.a < -745.)return 0.;
    return fmax(fabs(a.a-b.a),fabs(a.b-b.b));
}
__device__ double gap(S a,S b){return fmax(err(a.p,b.p),err(a.q,b.q));}
extern "C" __global__ void verify(double *x,double *y,double *states,int *period,int N,double tol,double *errout,double *lmout){
    int j=blockIdx.x*blockDim.x+threadIdx.x;
    if(j>=N||period[j]<=0)return;
    int t=period[j];period[j]=0;
    S a={{states[j],states[j+N]},{states[j+2*N],states[j+3*N]}};
    Z L={x[j],y[j]};
    double ll=log(hypot(L.a,L.b)),m=0.,n=0.;
    S b=a;
    for(int k=1;k<=t;k++){
        if(!advance(b,L))return;
        if(k<t&&t%k==0&&gap(a,b)<=tol)return;
    }
    S c=b;
    for(int k=0;k<t;k++)if(!advance(c,L))return;
    double worst=0.;
    for(int k=0;k<t;k++){
        worst=fmax(worst,fmax(gap(a,b),gap(b,c)));
        if(worst>tol)return;
        double old=m;m=n+ll+c.p.a;n=old+ll+c.q.a;
        if(!advance(a,L)||!advance(b,L)||!advance(c,L))return;
    }
    worst=fmax(worst,fmax(gap(a,b),gap(b,c)));
    double lm=t%2?(m+n)*.5:fmax(m,n);
    if(worst>tol||!(lm<0.))return;
    period[j]=t;errout[j]=worst;
    lmout[j]=lm < -1e290 ? -1./0. : lm;
}
"""
@lru_cache(None)
def kernels():
    import sys
    from pathlib import Path
    vendor = Path(__file__).resolve().parent / 'triton-runtime'
    if vendor.is_dir() and str(vendor) not in sys.path:
        sys.path.insert(0, str(vendor))
    import spire_triton
    cp,_=gpu_engine._load()
    mod,search=spire_triton.compile_kernel(cp)
    check=cp.RawKernel(VERIFY,'verify',options=('--std=c++11','--fmad=false'))
    return mod,search,check

def run(x,y,limit,tol,cancel):
    cp,_=gpu_engine._load()
    mod,search,check=kernels()
    n=len(x);grid=((n+127)//128,);block=(128,)
    state=cp.zeros((9,n),cp.float64)
    codes=cp.zeros(n,cp.int32);steps=cp.zeros_like(codes)
    args=(cp.asarray(x),cp.asarray(y),state,codes,steps,np.int32(n))
    for start in range(1,limit+1,512):
        if cancel is not None and cancel.is_set():raise CancelledError()
        search(grid,block,args+(np.int32(start),np.int32(min(limit,start+511)),
                                np.float64(tol*.25),np.uint64(0),np.uint64(0)))
        if not bool(cp.any(codes==0).item()):break
    closure=cp.full(n,cp.nan);lm=cp.full(n,cp.nan)
    check(grid,block,args[:4]+(np.int32(n),np.float64(tol),closure,lm))
    return [cp.asnumpy(a) for a in (codes,steps,closure,lm,state[8])]

def refine(x,y,result,settings,cancel):
    base=result['code'].ravel()
    ix=np.flatnonzero((base==0)|(base==-1)|(base==-4))
    limit=max(32768,int(settings['max_steps']))
    tol=float(settings['tolerance'])
    rx=np.asarray(x,dtype='d').ravel();ry=np.asarray(y,dtype='d').ravel()
    with gpu_engine._LOCK:
        for start in range(0,len(ix),131072):
            sel=ix[start:start+131072]
            code,steps,err,lm,skip=run(rx[sel],ry[sel],limit,tol,cancel)
            ok=code>0
            at=sel[ok]
            result['guard'].flat[at]=np.where(base[at]==0,10,np.where(skip[ok]>0,11,12))
            result['steps'].flat[at]=steps[ok]+3*code[ok]
            result['closure'].flat[at]=err[ok]
            result['log_multiplier'].flat[at]=lm[ok]
            result['zero_flushes'].flat[at]=skip[ok]
            base[at]=code[ok]
    return result