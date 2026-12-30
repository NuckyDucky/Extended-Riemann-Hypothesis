"""Quaternion extension of the Dottie spire map F_L(P,Q) = (exp(LQ), exp(-LP)).
Checks the predicted transverse multiplier against direct quaternion iteration.
Prediction: a perturbation w perpendicular to the slice C_i = span(1,i) evolves by
  w -> s(z) * (c w),  s(z) = Im(e^z)/Im(z)  (real),   c = L or -L,  z = LQ or -LP.
"""
import numpy as np, cmath, math

def qmul(a,b):
    a0,a1,a2,a3=a; b0,b1,b2,b3=b
    return np.array([a0*b0-a1*b1-a2*b2-a3*b3, a0*b1+a1*b0+a2*b3-a3*b2,
                     a0*b2-a1*b3+a2*b0+a3*b1, a0*b3+a1*b2-a2*b1+a3*b0])
def qexp(q):
    a=q[0]; v=q[1:]; r=np.linalg.norm(v)
    s=1.0 if r==0 else math.sin(r)/r
    return math.exp(a)*np.concatenate([[math.cos(r)], s*v])
def cq(z): return np.array([z.real, z.imag, 0.0, 0.0])
def s(z): return 1.0 if z.imag==0 else math.exp(z.real)*math.sin(z.imag)/z.imag

def find_cycle(L, n=20000, pmax=400, tol=1e-11):
    P,Q=1+0j,1+0j
    for _ in range(n):
        try: P,Q=cmath.exp(L*Q),cmath.exp(-L*P)
        except OverflowError: return None
        if abs(P)>1e200 or abs(Q)>1e200: return None
    orb=[(P,Q)]
    for k in range(1,pmax+1):
        try: P,Q=cmath.exp(L*Q),cmath.exp(-L*P)
        except OverflowError: return None
        orb.append((P,Q))
        if abs(P-orb[0][0])<tol and abs(Q-orb[0][1])<tol: return orb[:k]
    return None

def predicted(L, orb):
    # 2x2 real maps on perp = span(j,k) under left multiplication; track as complex numbers
    # Represent perp vector w = c j + d k by omega = c + d i  (w = omega * j, omega in C_i).
    # Left mult by complex c acts on omega j as (c*omega) j  -> complex multiplication.
    p=len(orb)
    Mpar=np.eye(2,dtype=complex); Mperp=np.eye(2,dtype=complex); Nneg=0
    for (P,Q) in orb:
        z1, z2 = L*Q, -L*P
        par=np.array([[0, cmath.exp(z1)*L],[-cmath.exp(z2)*L, 0]])
        s1,s2=s(z1),s(z2); Nneg+= (s1<0)+(s2<0)
        perp=np.array([[0, s1*L],[-s2*L, 0]])
        Mpar=par@Mpar; Mperp=perp@Mperp
    return Mpar,Mperp,Nneg

def direct_perp(L, orb, eps=1e-7):
    """Iterate the true quaternion map from the cycle with a j-perturbation in P (then in Q)."""
    cols=[]
    for comp in (0,1):
        P=cq(orb[0][0]); Q=cq(orb[0][1])
        e=np.array([0,0,eps,0.0])
        if comp==0: P=P+e
        else: Q=Q+e
        Lq=cq(L)
        for _ in range(len(orb)):
            P,Q=qexp(qmul(Lq,Q)), qexp(qmul(-Lq,P))
        col=[]
        for X in (P,Q):
            col.append(complex(X[2],X[3])/eps)   # omega coordinate of the perp part
        cols.append(col)
    return np.array(cols).T

rng=np.random.default_rng(1)
rows=[]
tested=0
for trial in range(4000):
    L=complex(rng.uniform(-1.2,1.2), rng.uniform(0,1.2))
    orb=find_cycle(L)
    if orb is None: continue
    Mpar,Mperp,Nneg=predicted(L,orb)
    D=direct_perp(L,orb)
    err=np.abs(D-Mperp).max()/max(1,np.abs(Mperp).max())
    lam_par=np.linalg.eigvals(Mpar); lam_perp=np.linalg.eigvals(Mperp)
    rows.append((L,len(orb),err,max(abs(lam_par)),max(abs(lam_perp)),Nneg))
    tested+=1
    if tested>=40: break
print("cycles tested",tested)
print("max relative error predicted vs direct transverse monodromy: %.2e"%max(r[2] for r in rows))
print("all |lambda_perp| <= |lambda_par|:", all(r[4]<=r[3]*(1+1e-9) for r in rows))
for r in rows[:12]:
    print("L=%.3f%+.3fi p=%3d  |lam_par|=%.3e |lam_perp|=%.3e  N_neg=%d"%(r[0].real,r[0].imag,r[1],r[3],r[4],r[5]))
