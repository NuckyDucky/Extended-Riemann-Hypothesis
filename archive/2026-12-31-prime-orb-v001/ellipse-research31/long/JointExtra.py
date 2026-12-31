"""Finite algebraic and numerical checks for JointModes, JointWidth and JointDyadic."""
import os
for key in ('OMP_NUM_THREADS','OPENBLAS_NUM_THREADS','MKL_NUM_THREADS'):
    os.environ[key]='1'
import numpy as np
import pathlib, hashlib, json
from fractions import Fraction
from math import comb, pi, log
from Defect import forms, chi
from Verify import ellipse


def commutator_check():
    rows=ellipse(10000)
    count=0
    # Arbitrary integer multiplier. The difference identity is independent of smoothness.
    def u(k):return (139*k**3+7*k-30)%131
    for ar in rows:
        a=lambda n:ar[n] if n>=1 else 0
        for n in range(1,len(ar)):
            lhs=u(n)*(a(n)-(4*a(n//2) if n%2==0 else 0)+(4*a(n//4) if n%4==0 else 0))
            rhs=u(n)*a(n)
            if n%2==0:
                j=n//2
                rhs-=4*u(j)*a(j)+4*(u(2*j)-u(j))*a(j)
            if n%4==0:
                j=n//4
                rhs+=4*u(j)*a(j)+8*(u(2*j)-u(j))*a(j)+4*(u(4*j)-2*u(2*j)+u(j))*a(j)
            assert lhs==rhs
            count+=1
    return count


def column_check():
    count=0
    for width in (12,24,48,96):
        for j0 in (0,2,5):
            # Quadratic nonincreasing synthetic column in logarithmic coordinates.
            phi=[Fraction(max(0,width-j0-j)**2,width**2) for j in range(241)]
            r=[]
            for j in range(len(phi)):
                c=1 if j%2==0 else -5
                r.append(c*phi[j]-(c*phi[j-2] if j>=2 else 0)+(5*r[j-1] if j else 0))
                assert r[j]>=0
                assert sum(r[k]*(1 if (j-k)%2==0 else -5) for k in range(j+1))==c*phi[j]
                count+=1
    return count


def winding(H,nd):
    ar=forms(2*H-1).astype(float)
    scale=np.arange(1,2*H,dtype=float)
    taper=chi(scale/H)
    out=[]
    for d,m in ((2,2),(5,1)):
        b=ar.copy()
        for k in range(1,m+1):
            block=b[:,::d**k]
            block+=comb(m,k)*(-d)**k*ar[:,:block.shape[1]]
        b=b[:,1:]*taper
        active=np.any(b!=0,axis=0)
        f=b[:,active]
        logs=np.log(scale[active])
        for k in range(5):
            center=1+2j*pi*k/log(d)
            pts=center+.025*np.exp(2j*pi*np.arange(nd)/nd)
            values=f@np.exp(-np.outer(logs,pts))
            step=np.angle(np.roll(values,-1,axis=1)/values)
            winds=np.rint(step.sum(axis=1)/(2*pi)).astype(int)
            expected=[m-int(k==0),m]
            assert winds.tolist()==expected
            out.append(dict(d=d,m=m,k=k,winding=winds.tolist(),
                            min_sampled_modulus=float(np.min(abs(values))),
                            max_step_radians=float(np.max(abs(step)))))
    return out


if __name__=='__main__':
    H=2**14
    coarse=winding(H,64)
    fine=winding(H,128)
    assert [j['winding'] for j in coarse]==[j['winding'] for j in fine]
    print(json.dumps(dict(sha256=hashlib.sha256(pathlib.Path(__file__).read_bytes()).hexdigest(),
        integer_commutators=commutator_check(),rational_column_checks=column_check(),
        H=H,radius=.025,angular_samples=[64,128],sampled_circles=fine,
        scope='Exact finite difference identity for two actual rows against an arbitrary multiplier. Exact 5-column division with synthetic quadratic taper. Sampled binary64 winding at fixed Gevrey-2 switch and two mesh sizes, not certified root counts or positions.'),indent=2))
