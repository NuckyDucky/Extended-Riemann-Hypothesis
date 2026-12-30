"""Two windows and 50 normalized trims, evaluated from a common table by
polynomial moments in outward ball arithmetic. Includes an independent
Mellin sign bracket for Delta. All logarithmic shifts are exact rationals.
"""
from pathlib import Path
import csv,hashlib,json,sys
from math import comb,factorial
from Dip import delta,sha
from StitchTest import acb,arb,ctx,root,flint,spline
ctx.prec=192
N=9
names=['zeta','shifted','delta','deltaPair']
t=[14,14,9]

def basis(tau):
    assert arb(2**20).log()>arb(27)/2
    data=[]
    with (root/'powers.csv').open() as f:
        next(f)
        for row in csv.reader(f):
            n,p,r,trace=map(int,row[:4])
            y=arb(n).log()
            if y>arb(27)/2:break
            if y<3:continue
            assert n==p**r and trace==tau[n]-(p**11*tau[n//p**2] if r>1 else 0)
            lp=arb(p).log()
            a=lp*(acb(-arb(1)/2,-14)*y).exp()
            d=lp*trace*(acb(-6,-9)*y).exp()
            data.append((y,[a,a*(y/4).exp(),d,d*acb(0,-5*y/2).exp()]))
    return data

def windows(data):
    # F(u)=sum_{log n>u} a(n)(log n-u)^8 / 8!
    M=[[acb(0) for j in range(N)] for _ in names]
    F={}
    j=len(data)-1
    for u in range(5400,1199,-1):
        x=arb(u)/400
        while j>=0 and data[j][0]>x:
            y,a=data[j]
            z=arb(1)
            for k in range(N):
                for i in range(len(names)):M[i][k]+=z*a[i]
                z*=y
            j-=1
        assert j<0 or data[j][0]<x
        g=[comb(8,k)*(-x)**(8-k) for k in range(N)]
        F[u]=[sum(g[k]*m[k] for k in range(N))/factorial(8) for m in M]
    assert j==-1
    w=[]
    for i in range(len(names)):
        values=[]
        for h in range(-600,1):
            x=sum((-1)**k*comb(N,k)*F[1800+h+400*k][i] for k in range(N+1))
            if i<2:
                z=acb(arb(1)/2+arb(i)/4,-14)
                H=((3*z/2).exp()-(z/2).exp())/z
                x-=(z*h/400).exp()*H**N
            values.append(x)
        w.append(values)
    # Direct cross-check of the Delta endpoints by termwise spline evaluation.
    for h in [-150,-100,-50,0]:
        v=acb(0)
        for y,a in data:
            b=spline(2*y-arb(h)/50,N)
            if b is not None:v+=b*a[2]
        assert v.overlaps(w[2][4*(h+150)])
    return w

def mellin(tau,y):
    s=acb(6,y)
    total=arb(0)
    for n in range(1,17):
        u=acb(2*n*arb.pi())
        total+=2*tau[n]*(u.gamma_upper(s)*(-s*u.log()).exp()).real
    # For n>=17 use |tau(n)|<=n^7, t^5<=e^{5(t-1)}, ratio<1/100.
    tail=arb(2)*17**7*(-34*arb.pi()).exp()/(34*arb.pi()-5)*100/99
    assert (arb(18)/17)**7*(-2*arb.pi()).exp()<arb(1)/100
    assert abs(total)>tail
    return total,tail

def delta_check(tau,start=9):
    a,b=arb(start),arb(start+1)
    va,_=mellin(tau,a)
    vb,_=mellin(tau,b)
    assert va*vb<0
    for j in range(61):
        c=(a+b)/2
        vc,tail=mellin(tau,c)
        if va*vc<0:b,vb=c,vc
        else:a,va=c,vc
    assert va*vb<0
    return acb(arb(1)/2,a.union(b)),dict(left=str(a),right=str(b),leftValue=str(va),rightValue=str(vb),tail=str(tail))

def recover_pair(values,refs):
    # A 1/4 shift. Use four readings and predict a fifth.
    a,b,c,d,e=[values[i*100] for i in range(5)]
    D=a*c-b*b
    assert abs(D)>0
    s=(a*d-b*c)/D
    p=(b*d-c*c)/D
    z=(s*s-4*p).sqrt()
    u,v=[acb(arb(1)/2,arb(23)/2)+4*((s+w)/2).log() for w in (z,-z)]
    if u.imag>v.imag:u,v=v,u
    assert u.imag<v.imag
    errs=[abs(u-refs[0]),abs(v-refs[1])]
    one=acb(arb(1)/2,arb(23)/2)+4*(b/a).log()
    adj=abs(s*d-p*c-e)/abs(e)
    bad=abs(b**4/a**3-e)/abs(e)
    return dict(frequency='23/2',step='1/4',readings=[str(x) for x in [a,b,c,d,e]],
                oneMode=str(one),twoModes=[str(u),str(v)],determinant=str(D),
                distances=[str(x) for x in errs],oneModeRelative=str(bad),twoModeRelative=str(adj))

def run():
    assert __debug__
    tau,digest=delta()
    data=basis(tau)
    w=windows(data)
    rz=acb.zeta_zero(1)
    rd,check=delta_check(tau)
    ref=[rz,rz+arb(1)/4,rd]
    re,check2=delta_check(tau,13)
    records=[]
    pairs={}
    for i,arr in enumerate(w):
        for j in range(51):
            if i==3 and j in [0,50]:
                pairs[j]=recover_pair(arr,[rd,re])
                print(j,pairs[j]['twoModes'],pairs[j]['distances'],pairs[j]['oneModeRelative'],pairs[j]['twoModeRelative'])
            if i<3 and j in [0,1,2,5,10,25,50]:
                a,u,v=arr[0],arr[200],arr[400]
                assert abs(a)>0 and (u/a).real>0
                pred=acb(arb(1)/2,t[i])+2*(u/a).log()
                err=abs(pred-ref[i])
                held=abs(u*u/a-v)/abs(v)
                gap=abs(u)**2-abs(a)**2
                records.append(dict(family=names[i],depth=j,readings=[str(x) for x in [a,u,v]],
                                    estimate=str(pred),distance=str(err),relative=str(held),gap=str(gap)))
                if j in (0,50):print(names[i],j,float(pred.real),float(pred.imag),float(err),float(held),float(gap),flush=True)
            if j<50:
                B=9*4**(j+1)
                arr=[(B*x-y)/(B-1) for x,y in zip(arr,arr[1:])]
    out=dict(N=N,frequency=t,rawWindows=601,powers=len(data),first='-3/2',step='1/400',
        spacing='1/2',precision=ctx.prec,flint=flint.__version__,references=[str(z) for z in ref],
        deltaBracket=check,secondBracket=check2,secondZero=str(re),pairs=pairs,results=records,coefficients=digest,
        hashes={n:sha(n) for n in ['FilterTest.py','StitchTest.py','Dip.py','powers.csv']})
    (root/'FilterTest.json').write_text(json.dumps(out,indent=2)+'\n')

if __name__=='__main__':run()
