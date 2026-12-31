"""Finite quaternion Mellin enclosures. python -B Packed.py 640
Uses the exact GridBalls spectral bracketer incl. its analytic residual.
Run with python-flint 0.9.0, no optimized (-O) mode.
"""
import hashlib
import json
from pathlib import Path
import runpy
import sys
import flint
from flint import arb, acb, ctx

assert __debug__ and sys.dont_write_bytecode
prior = Path(__file__).resolve().parents[2] / 'hex-final31'
source = prior / 'GridBalls.py'
digest = hashlib.sha256(source.read_bytes()).hexdigest()
assert digest == '6c94cffda8389c361f02ae250097ec857b74ca3bcefcf3efa4a2ec680aa2a42e'
lib = runpy.run_path(str(source))
I, pi, roots = lib['I'], lib['pi'], lib['roots']
alpha = 1/pi

class Q:
    """a+bJ in two complex balls."""
    __slots__ = ('a','b')
    def __init__(self,a,b=0):
        self.a, self.b = acb(a), acb(b)
    def bar(self):
        return Q(self.a.conjugate(),-self.b)
    def __add__(x,y):
        return Q(x.a+y.a, x.b+y.b)
    def __sub__(x,y):
        return Q(x.a-y.a, x.b-y.b)
    def __mul__(x,y):
        return Q(x.a*y.a-x.b*y.b.conjugate(),x.a*y.b+x.b*y.a.conjugate())
    def norm2(x):
        return abs(x.a)**2+abs(x.b)**2
    def norm(x):
        return x.norm2().abs_upper().sqrt()
    def imag_norm(x):
        return Q(I*x.a.imag,x.b).norm()
    def scale(x,d):
        return Q(x.a*d,x.b*d)
    def inv(x,tag):
        d = x.norm2()
        if not d > 0:
            raise ArithmeticError(tag)
        return x.bar().scale(1/d)

class Ball:
    """Euclidean four-ball with a rounded enclosure of its nominal center."""
    __slots__=('c','r')
    def __init__(self,c,r):
        self.c,self.r=c,r.abs_upper()
    def bar(x):
        return Ball(x.c.bar(),x.r)
    def __sub__(x,y):
        return Ball(x.c-y.c,x.r+y.r)
    def __mul__(x,y):
        return Ball(x.c*y.c,x.c.norm()*y.r+x.r*y.c.norm()+x.r*y.r)
    def inv(x,tag):
        # Inversion of an off-origin ball is another ball.
        d=x.c.norm2()-x.r**2
        if not d>0: raise ArithmeticError(tag)
        return Ball(x.c.bar().scale(1/d),x.r/d)
    def ad(x,y,tag):
        # For v in x, angle sin(v,x.c) <= x.r / |x.c|. Unit action
        # v^-1 y v fixes the scalar and rotates by twice the axial angle.
        d=x.c.norm2()
        if not d>x.r**2: raise ArithmeticError(tag)
        return Ball(x.c.inv(tag)*y.c*x.c,y.r+2*y.c.imag_norm()*x.r/d.sqrt())

def pivots(seq,n,offset):
    a=[[seq[offset+i+j] for j in range(n+1)] for i in range(n+1)]
    out=[]
    for k in range(n+1):
        p=a[k][k]
        out.append(p)
        inv=p.inv(f'pivot({offset},{k})')
        for i in range(k+1,n+1):
            c=a[i][k]*inv
            for j in range(k+1,n+1):
                a[i][j]=a[i][j]-c*a[k][j]
    return out

def untwist(raw):
    y=raw[-1]
    for j in reversed(range(len(raw)-1)):
        v=raw[j]-y.bar()
        tag=f'untwist({j})'
        y=v.ad(y,tag) if isinstance(v,Ball) else v.inv(tag)*y*v
    return y

def extract(seq,n):
    p,q=[pivots(seq,n,k) for k in (0,1)]
    # Conjugating this symmetric Hankel matrix gives its adjoint.
    # Each leading Schur pivot in the adjoint is the conjugate pivot.
    left=untwist([b*a.inv('left') for a,b in zip(p,q)])
    right=untwist([b.bar()*a.bar().inv('right') for a,b in zip(p,q)]).bar()
    return left,right

def decode(z,n):
    center=2*I*(pi*(n+1)).log()
    rotated=z*center.exp()
    if not (rotated.real > 0 or abs(rotated.imag) > 0):
        raise ArithmeticError('log cut')
    return ((rotated.log()-center)/(-2*I)).exp()

def recover_w(left,right):
    t=left.a.imag
    if not abs(t)>0: raise ArithmeticError('real left')
    den=t+right.a.imag
    if not abs(den)>0: raise ArithmeticError('south pole')
    return -I*right.b/den

def u_error(left,unit,n):
    z=left.c.a/unit
    u=decode(z,n)
    # Along the segment d log = dz/z. Guard both 0 and the cut.
    rotated=z*(2*I*(pi*(n+1)).log()).exp()
    if not abs(z)>left.r or not (rotated.real > left.r or abs(rotated.imag)>left.r):
        raise ArithmeticError('log cut')
    eps=left.r/(2*(abs(z)-left.r))
    return bound(abs(u-roots[n])+abs(u)*eps.expm1())

def radial(data,n,N,unit,ref,b,w):
    seq=[Ball(Q(unit**((N+k)%4))*g.c,g.r) for k,g in enumerate(data)]
    left,right=extract(seq,n)
    out={'z':bound((left.c-ref).norm()+left.r),
         'right':bound((right.c-b.inv('b')*ref*b).norm()+right.r)}
    try:
        out['u']=u_error(left,unit,n)
    except ArithmeticError as e:
        out['decode']=str(e)
    try:
        w0=recover_w(left.c,right.c)
        t=left.c.a.imag
        if not abs(t)>left.r: raise ArithmeticError('real left')
        den=abs(t+right.c.a.imag)-left.r-right.r
        if not den>0: raise ArithmeticError('south pole')
        # Combine J,K and I errors of the right ball by Cauchy-Schwarz.
        delta=(abs(w0)*left.r+(1+abs(w0)**2).sqrt()*right.r)/den
        out['w']=bound(abs(w0-w)+delta)
    except ArithmeticError as e:
        out['stop']=str(e)
    return out

def bound(e):
    u=e.abs_upper()
    if not u.is_finite() or not u>0: raise ArithmeticError('unbounded')
    k=int((-u.log()/arb(10).log()).lower().floor().unique_fmpz())
    assert u < arb(10)**(-k)
    return k

def targets(n):
    rate=-2*I*roots[n].log()
    return rate.exp(),(rate*alpha).exp()

def trial(data,n,N,rotate):
    out={}
    try:
        unit=I if rotate else acb(1)
        node,w=targets(n)
        b=Q(1,w)
        ref=Q(unit*node)
        if isinstance(data[0],Ball):
            return radial(data,n,N,unit,ref,b,w)
        seq=[Q(unit**((N+k)%4))*g for k,g in enumerate(data)]
        left,right=extract(seq,n)
        out['z']=bound((left-ref).norm())
        out['right']=bound((right-b.inv('b')*ref*b).norm())
        try:
            out['u']=bound(abs(decode(left.a/unit,n)-roots[n]))
        except ArithmeticError as e:
            out['decode']=str(e)
        out['w']=bound(abs(recover_w(left,right)-w))
    except ArithmeticError as e:
        out['stop']=str(e)
    return out

def channel(t,n):
    assert t>=100
    modes=[((-arb(1)/2-2*I*t)*u.log()).exp() for u in roots[:n+1]]
    gap=2*(roots[n].arg()-roots[n+1].arg())
    assert gap>0
    err=abs(modes[-1])*(100+3*(n+1))*abs(roots[n]).sqrt()*(t+2)*(-gap*t).exp()
    return sum(modes),err

def pack(pair,noise):
    (a,da),(b,db)=pair
    ra=da+(abs(a)+da)*noise
    rb=db+(abs(b)+db)*noise
    return Ball(Q(a,b),(ra**2+rb**2).sqrt())

def single(disks,noise,n):
    # Scalar analogue with the same inversion and radius rules.
    # The ratio of the two final Schur pivots equals the determinant quotient.
    seq=[Ball(Q(a),da+(abs(a)+da)*noise) for (a,da),_ in disks]
    try:
        p,q=[pivots(seq,n,k)[-1] for k in (0,1)]
        return u_error(q*p.inv('scalar'),acb(1),n)
    except ArithmeticError:
        return None

def sanity():
    # A genuinely real multiplier makes the unrotated chart singular.
    # Confirm that an i-modulation of these very same two readings recovers w.
    b=Q(1,acb(2,-3))
    seq=[Q(acb(2,1))*b,Q(acb(4,2))*b]
    l,r=extract(seq,0)
    try:
        recover_w(l,r)
        raise AssertionError('accepted real test node')
    except ArithmeticError as e:
        assert str(e)=='real left'
    l,r=extract([seq[0],Q(I)*seq[1]],0)
    assert abs(recover_w(l,r)-b.b)<arb(10)**(-50)
    # Adjoint shortcut is checked by a separate elimination. Correct order
    # matters already with two arbitrary noncommuting samples.
    test=[Q(acb(k*k+1,k),acb(k+3,k**3)) for k in range(6)]
    original=pivots(test,2,0)
    conjugate=pivots([q.bar() for q in test],2,0)
    for x,y in zip(original,conjugate):
        assert (x.bar()-y).norm()<arb(10)**(-50)

def run():
    sanity()
    old=json.loads((prior/'Balls.json').read_text())
    rows=[]
    for row in old['rows']:
        n,N=row['n'],row['start']
        tags=range(N,N+row['tags'])
        raw=[Q(lib['observation'](t,n,None),lib['observation'](t+alpha,n,None)) for t in tags]
        disks=[(channel(t,n),channel(t+alpha,n)) for t in tags]
        vals=[]
        for s,k in row['abs_error_below_ten_to_minus'].items():
            def add_noise(x):
                return x if s=='None' else x+lib['disk'](abs(x)*arb(10)**(-int(s)))
            data=[Q(add_noise(g.a),add_noise(g.b)) for g in raw]
            noise=arb(0) if s=='None' else arb(10)**(-int(s))
            balls=[pack(pair,noise) for pair in disks]
            vals.append(dict(p=s,old_u=k,single_u=single(disks,noise,n),
                             plain=trial(data,n,N,False),rotated=trial(data,n,N,True),
                             ball=trial(balls,n,N,False),ball_i=trial(balls,n,N,True)))
        rows.append(dict(n=n,start=N,tags=len(tags),complex_readings=2*len(tags),tests=vals))
    print(json.dumps(dict(dps=ctx.dps,flint=flint.__version__,GridBalls_sha256=digest,rows=rows),indent=2))

if __name__=='__main__':run()
