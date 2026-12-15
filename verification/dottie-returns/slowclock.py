"""Check a directed strand independently of its companion (no interpolation)."""
import cmath,math
from flint import arb,acb,ctx

def guess(x,y,sign,limit=8192):
    # Binary64 proposes an even length and a burn-in. Both are checked afresh.
    L=sign*complex(x,y); z=0j; anchor=0j; start=0
    for n in range(2,limit+1,2):
        if not (-120<z.real<100 and abs(z.imag)<1e5):break
        u=L*cmath.exp(z)
        if not (-120<u.real<100 and abs(u.imag)<1e5):break
        z=-L*cmath.exp(u)
        if abs(z-anchor)<1e-9:
            return n-start,n
        if n&(n-1)==0 or n%1024==0:anchor=z;start=n
    return 0,0

def ball(K,r,burn,cap_pow=120):
    """Return an entry time, or zero if no disk passes. Work in the lifted plane.
    For |h|<=d<=1/2 the local gain is at most |K exp(z)| (1+2d).
    Include roundoff on the center. Contract a closed disk, disjoint from
    the cap at every phase and disjoint from itself at every earlier even time.
    """
    if r<2 or r%2 or burn<2 or burn%2:return 0
    eps=arb(2)**(-cap_pow)
    z=acb(0);d=eps
    for j in range(burn):
        if not (d<0.5 and abs(z.real)<150 and abs(z.imag)<1e6):return 0
        w=K*z.exp();K=-K
        d=(w.rad()+w.abs_upper()*(1+2*d)*d).upper()
        z=w.mid()
    origin=z
    for exponent in (22,30,38):
        rad=arb(2)**(-exponent)
        if not d<rad:continue
        v=origin;rho=rad;gain=arb(1);A=K
        for i in range(r):
            if not (rho<0.5 and abs(v.real)<150 and abs(v.imag)<1e6 and abs(v)>rho+eps):break
            if i and i%2==0 and not abs(v-origin)>rho+rad:break
            w=A*v.exp();A=-A
            g=w.abs_upper()*(1+2*rho)
            rho=(w.rad()+g*rho).upper();gain=(gain*g).upper();v=w.mid()
        else:
            if gain<1 and abs(v-origin)+rho<rad:return exponent
    return 0

def regular(x,y,sign):
    r,n=guess(x,y,sign)
    if not r or r>1024:return 0,0,0
    with ctx.workprec(160):
        L=sign*acb(x,y)
        # Try early capture first for slowly settling orbits.
        for burn in dict.fromkeys([min(n,max(32,r)),n] if n<4096 else [max(32,r),1024,4096]):
            k=ball(L,r,burn)
            if k:return r,burn,k
    return 0,0,0
