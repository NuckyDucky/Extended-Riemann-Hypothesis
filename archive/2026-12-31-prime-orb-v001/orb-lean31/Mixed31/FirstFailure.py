"""Certified adjacent indices, closest point and exact positive null vector.
Run with python-flint 0.9.0 and Python assertions on. The proof for all earlier
indices is given in Mixed.md. This script only encloses the endpoint data.
"""
from flint import arb,acb,ctx
from pathlib import Path
import json,sys,hashlib
if not __debug__:raise RuntimeError("Assertions required")
N=22882223698191 # size before failure. Entries are numbered starting at zero.
def level(t):
    alpha=(-t/t.sinh()).acos()
    x=t.cosh()*alpha.sin()
    return 2*(alpha+x)-arb.pi(),x
def upper(i,K):
    pi=arb.pi()
    lo,hi=arb(1),arb(64)
    want=2*pi*(i+1)
    assert level(lo)[0]<want<level(hi)[0]
    for j in range(K):
        t=(lo+hi)/2
        v=level(t)[0]
        if v<want:lo=t
        elif v>want:hi=t
        else:raise ArithmeticError("ambiguous bisection")
    assert level(lo)[0]<want<level(hi)[0]
    t=lo.union(hi)
    z=acb(level(t)[1],t)
    assert z.real>0 and z.imag>0
    assert pi*i+pi/2<abs(z)<pi*(i+1)+1
    return z,lo,hi
def run(digits,steps):
    ctx.dps=digits
    pi=arb.pi()
    a=1/pi
    b=1/arb(1).exp()
    delta=b-a
    k=(b+a)/delta
    assert arb('13.84')<k<arb('13.85')
    modes={}
    angles={}
    for i in (0,1,3,N-1,N):
        z,l,h=upper(i,steps)
        t=2*delta*abs(z).log()
        angles[i]=t
        modes[str(i)]=dict(root=str(z),lo=str(l),hi=str(h),theta=str(t),
                            x=str(t.sin()),y=str((k*t).sin()))
    u,v,w,r,t=[angles[i] for i in (0,1,3,N-1,N)]
    assert 0<u<arb('.18')<v<w<pi/2<pi<r<t<14*pi/k
    assert 13*pi+arb('.1')<k*(pi-arb('.18'))<k*pi<14*pi-arb('.1')
    assert (arb('13.5')*pi)<k*pi
    assert k*r<k*t<14*pi
    def X(z):return z.sin()
    def Y(z):return (k*z).sin()
    rho=(Y(u)-Y(r))/(X(u)-X(r))
    h=rho*X(u)-Y(u)
    assert h.overlaps(rho*X(r)-Y(r))
    assert arb('8.99')<rho<9 and arb('6.45e-14')<h<arb('6.46e-14')
    assert rho*2/pi*arb('.18')-1>arb('.02')>h
    assert 2/pi*arb('.1')>h
    assert X(u)>0 and X(w)>0 and X(t)<0
    assert Y(w)<0<Y(u) and Y(t)<0
    assert Y(w)/X(w)<Y(t)/X(t)<Y(u)/X(u)
    assert rho*X(t)-Y(t)<0
    def det(x,y):return X(x)*Y(y)-Y(x)*X(y)
    ds=(det(w,t),det(t,u),det(u,w))
    assert all(x<0 for x in ds)
    c=[x/sum(ds) for x in ds]
    assert all(0<x<1 for x in c)
    assert sum(c).contains(1)
    for fun in (X,Y):
        assert sum(f*fun(z) for f,z in zip(c,(u,w,t))).contains(0)
    hx=h*rho/(1+rho**2)
    hy=-h/(1+rho**2)
    lam=(hx-X(r))/(X(u)-X(r))
    assert 0<lam<1
    assert (lam*Y(u)+(1-lam)*Y(r)).overlaps(hy)
    best=h*h/(2*(1+rho**2))
    assert arb('2.54625909e-29')<best<arb('2.54625910e-29')
    assert best.overlaps((hx*hx+hy*hy)/2)
    return dict(dps=digits,steps=steps,N=N,first=N+1,k=str(k),delta=str(delta),
                modes=modes,rho=str(rho),h=str(h),sharp_energy=str(best),
                mass0=str(lam),massLast=str(1-lam),cancelling_indices=[0,3,N],
                dets=list(map(str,ds)),weights=list(map(str,c)))
def main():
    a,b=run(84,172),run(155,345)
    for key in ['rho','h','sharp_energy','mass0','massLast','delta','k']:
        assert arb(a[key]).overlaps(arb(b[key]))
        print(key,b[key][:44])
    for key in ['weights','dets']:
        for x,y in zip(a[key],b[key]):
            assert arb(x).overlaps(arb(y))
            print(key,y[:44])
    for i in a['modes']:
        for key in ('theta','x','y'):
            assert arb(a['modes'][i][key]).overlaps(arb(b['modes'][i][key]))
    data=(json.dumps([a,b],indent=2)+'\n').encode()
    file=Path(__file__).with_suffix('.json')
    if '--write' in sys.argv:
        if file.exists() and file.stat().st_nlink!=1:raise ValueError(file)
        file.write_bytes(data)
    assert file.read_bytes()==data
    print('First prefix',N+1,'adjacent indices verified twice.',hashlib.sha256(data).hexdigest())
if __name__=='__main__':main()
