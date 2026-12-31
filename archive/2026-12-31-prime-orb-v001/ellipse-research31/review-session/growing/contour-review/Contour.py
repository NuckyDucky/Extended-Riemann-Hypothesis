"""Root-free rectangle enclosures. Requires python-flint 0.9.0 and assertions."""
from flint import arb, acb, ctx
import flint, sys
if not __debug__:
    raise RuntimeError("enable assertions")
ctx.prec = int(sys.argv[1]) if len(sys.argv)>1 else 128
pi,I=arb.pi(),acb(0,1)
rot=(-I*pi/4).exp()
v=lambda r: (pi+r.log())/2
target = arb(2)**(-ctx.prec//2)
print("flint",flint.__version__,"bits",ctx.prec)
assert (arb(2).log()/2).sin()>arb(1)/3
assert arb(3).exp()>20

def g(y):
    t=y.exp()
    c=t.cosh()
    return 2*t*t*(c-t*t.sinh())/(c*(c*c+t*t))

def edges(a,b):
    L,R=acb(-1),acb(3)
    path=[L-I*b,R-I*b,R-I*a,L-I*a,L-I*b]
    return list(zip(path,path[1:]))

def regular(u,w,depth=0):
    # Enclose the whole complex segment on every successful subdivision.
    if g(u.union(w)).is_finite():
        return 1
    if depth>=25:
        raise ArithmeticError("possible pole on contour")
    mid=(u+w)/2
    return regular(u,mid,depth+1)+regular(mid,w,depth+1)

def enclosure(path,l):
    def integrand(y,_analytic):
        # All operations in y are meromorphic, with no branch choices.
        if l is None:
            return g(y)
        if l=="coordinate":
            return I*y.exp()*g(y)
        return g(y)*(-y/2+l*(-pi+2*I*y)).exp()
    raw=sum(acb.integral(integrand,start,end) for start,end in path)/(2*pi*I)
    return raw if l is None or l=="coordinate" else rot*raw

def band(a,b):
    path=edges(a,b)
    print("depths",a,b,"boxes",sum(regular(u,w) for u,w in path))
    count=enclosure(path,None)
    print("count",count)
    assert abs(count-1)<target
    ds=[enclosure(path,j) for j in range(3)]
    for j,d in enumerate(ds):
        print("moment",j,d)
    u=1/(ds[0]*ds[0])
    q=ds[1]/ds[0]
    print("u",u,"q",q,"modulus",abs(q))
    direct = enclosure(path,"coordinate")
    print("direct coordinate",direct)
    assert abs(u-direct)<target and (u-direct).contains(0)
    assert u.real>0 and u.imag>0
    assert (-pi+2*a).exp()<abs(q)<(-pi+2*b).exp()
    for name,r in [('rank one',ds[1]**2-ds[0]*ds[2]),
                   ('q formula',q-(2*I*u.log()).exp()),
                   ('root equation',u.cos()**2-u**2)]:
        print(name,r)
        assert r.contains(0) and abs(r)<target
    return ds

bottom1,bottom2=v(arb(2)/5),v(arb(1)/2)
one=band(arb(0),bottom1)
two=band(bottom1,bottom2)
for j in range(3):
    print("total at half",j,one[j]+two[j])
