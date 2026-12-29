"""Rigorous integer interval check of the scalar return disk. CPython 3, no packages."""
from functools import lru_cache
from math import factorial
import sys

if not __debug__:
    raise RuntimeError("Assertions must be enabled")
BITS=96
S=1<<BITS

def ceildiv(x,d):
    assert d>0
    return -((-x)//d)

class I:
    """Closed interval [l/S,h/S]. Constructor takes scaled integers."""
    __slots__=('l','h')
    def __init__(self,l,h=None):
        self.l=l
        self.h=l if h is None else h
        assert isinstance(self.l,int) and isinstance(self.h,int) and self.l<=self.h
    def __add__(x,y):
        if type(y)==int: y=I(y*S)
        return I(x.l+y.l,x.h+y.h)
    __radd__=__add__
    def __neg__(x): return I(-x.h,-x.l)
    def __sub__(x,y): return x+(-y)
    def __rsub__(x,y): return y+(-x)
    def __mul__(x,y):
        if type(y)==int: y=I(y*S)
        a,b,c,d=x.l*y.l,x.l*y.h,x.h*y.l,x.h*y.h
        return I(min(a,b,c,d)//S,ceildiv(max(a,b,c,d),S))
    __rmul__=__mul__
    def __truediv__(x,y):
        assert type(y)==int and y>0
        return I(x.l//y,ceildiv(x.h,y))
    def sq(x):
        return I(0 if x.l<=0<=x.h else min(x.l*x.l,x.h*x.h)//S,
                 ceildiv(max(x.l*x.l,x.h*x.h),S))
    def __repr__(x): return '[%.10g,%.10g]'%(x.l/S,x.h/S) # display only

# Taylor expansion through degree 26 on [-1/2,1/2].
# The error in each of exp, sin and cos is < 1/S.
ORDER=26
assert 2*S<2**(ORDER+1)*factorial(ORDER+1)
TAIL=I(-1,1)
ONE=I(S)
ZERO=I(0)
@lru_cache(8192)
def at(x,trig):
    shift=max(0,abs(x).bit_length()-BITS+1)
    v=I(x)/(1<<shift)
    assert -S//2<=v.l<=v.h<=S//2
    if trig:
        a,b=ONE,ZERO
        # Horner scheme for exp(i*v).
        for k in range(ORDER,0,-1):
            a,b=ONE-(b*v)/k,(a*v)/k
        a,b=a+TAIL,b+TAIL
        for _ in range(shift): a,b=a.sq()-b.sq(),2*a*b
        return a,b
    a=ONE
    for k in range(ORDER,0,-1): a=ONE+(a*v)/k
    a=a+TAIL
    for _ in range(shift): a=a.sq()
    return a

def exp(x):
    return I(at(x.l,False).l,at(x.h,False).h)

def cis(x):
    # Unit Lipschitz bound on both real components.
    mid=(x.l+x.h)//2
    err=I(mid-x.h,x.h-mid)
    return tuple(i+err for i in at(mid,True))

def add(z,w): return z[0]+w[0],z[1]+w[1]
def mul(z,w): return z[0]*w[0]-z[1]*w[1],z[0]*w[1]+z[1]*w[0]
def scale(a,z):return a*z[0],a*z[1]
def dot(z,w):return z[0]*w[0]+z[1]*w[1]
def sq(z):return z[0].sq()+z[1].sq()
def rot(z):return -z[1],z[0]
def ce(z):return scale(exp(z[0]),cis(z[1]))

# Dottie root by monotonicity of cos(x)-x in (0,1).
d0=739085133215160641655312
base=10**24
d=I(d0*S//base,ceildiv((d0+1)*S,base))
assert cis(I(d.l))[0].l>d.l and cis(I(d.h))[0].h<d.h
s=cis(d)[1]
rho=exp(-s)
c=ONE/4
offset=s-c,d
R2=sq(offset)
print("d, s, rho, squared radius",d,s,rho,R2)
assert rho.h*100<51*S
assert R2.l*10000>85**2*S and R2.h*10000<86**2*S

@lru_cache(8192)
def arc(lo,hi):
    dz=mul(offset,cis(I(lo,hi)))
    return dz,ce(add((c,ZERO),dz))

def test(L,t,derivative=False):
    dz,ez=arc(t.l,t.h)
    U=mul(L,ez)
    e=ce(scale(-1,U))
    T=mul(L,e)
    g=T[0]-c,T[1]
    if not derivative:
        return sq(g)-R2
    TL=mul(e,(1-U[0],-U[1]))
    Tz=scale(-1,mul(T,U))
    Tzz=mul(Tz,(1-U[0],-U[1]))
    Tt=mul(Tz,rot(dz))
    Ttt=add(mul(Tzz,mul(rot(dz),rot(dz))),scale(-1,mul(Tz,dz)))
    return 2*dot(g,TL),2*dot(g,rot(TL)),2*(sq(Tt)+dot(g,Ttt))

def corner():
    # Cover x=0,y=rho and its two adjoining boundary pieces.
    stop=S//16
    steps=32
    h=stop//steps
    maxx,maxmy,maxt=-100*S,-100*S,-100*S
    for j in range(-steps,steps):
        t=I(j*h,(j+1)*h)
        _,_,tt=test((ZERO,rho),t,True)
        maxt=max(maxt,tt.h)
        for k in range(steps):
            u=I(k*h,(k+1)*h)
            x=test((u,rho),t,True)[0]
            y=test((ZERO,rho-u),t,True)[1]
            maxx,maxmy=max(maxx,x.h),max(maxmy,-y.l)
    print("corner upper bounds H_x, -H_y, H_tt",maxx/S,maxmy/S,maxt/S)
    assert max(maxx,maxmy,maxt)<0
    return stop

def check(horizontal,width):
    # u=x on the upper horizontal, u=rho-y on the left vertical.
    # On that second edge we may include a tiny interval below y=0.
    hi=32*S if horizontal else rho.h
    todo=[(0,hi,-4*S,4*S,0)]
    ok=skip=depth=0
    worst=-100*S
    while todo:
        a,b,l,h,d0=todo.pop()
        depth=max(depth,d0)
        assert d0<80
        if b<=width and l>=-width and h<=width:
            skip+=1
            continue
        u=I(a,b)
        L=(u,rho) if horizontal else (ZERO,rho-u)
        if h-l<=S and b-a<=S:
            upper=test(L,I(l,h)).h
            if upper<0:
                worst=max(worst,upper)
                ok+=1
                continue
        if h-l>=b-a:
            m=(l+h)//2
            todo.extend(((a,b,l,m,d0+1),(a,b,m,h,d0+1)))
        else:
            m=(a+b)//2
            todo.extend(((a,m,l,h,d0+1),(m,b,l,h,d0+1)))
    print("top" if horizontal else "left", "direct",ok,"corner",skip,
          "max depth",depth,"worst direct upper bound",worst/S)

if __name__=='__main__':
    width=corner()
    check(True,width)
    check(False,width)
    print("PASS: both compact boundary segments and the neutral corner")
