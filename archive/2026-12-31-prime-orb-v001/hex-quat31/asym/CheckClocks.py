"""Winding separation, exact-grid Hankel enclosures and a branch-cut test.
Use python -B CheckClocks.py [640] with python-flint 0.9.0 and assertions.
"""
import hashlib, json, sys
from pathlib import Path
if not __debug__:
    raise RuntimeError("Enable assertions")
base = Path(__file__).resolve().parents[2]
grid = base / "hex-final31" / "GridBalls.py"
digest = hashlib.sha256(grid.read_bytes()).hexdigest()
assert digest == "6c94cffda8389c361f02ae250097ec857b74ca3bcefcf3efa4a2ec680aa2a42e"
sys.path.insert(0,str(grid.parent))
import GridBalls as G
from flint import arb, acb, ctx
pi, I = G.pi, G.I
e = arb(1).exp()
A = [1/pi,1/e]

def gap_bound(M):
    n, r = 0, 1
    while r < 2*M:
        n += 1
        r *= 2*(2*n+1)
    return 1/(16*e*e*M*(2*n+1))

def distance(x):
    return abs(x-(x+arb(1)/2).floor())

def separation():
    # In turns. Check the minimizing q and the finite e lower bound by intervals.
    saved = {}
    best = [(arb(2),0)]*3
    for q in range(1,20001):
        a,b = [distance(q*w) for w in A]
        assert b > gap_bound(q)
        assert a > 0
        assert a > b or b > a
        for h,x in enumerate([a,b,max(a,b)]):
            assert x < best[h][0] or x > best[h][0]
            if x < best[h][0]:
                best[h] = (x,q)
        if q in (2,20,200,1600,2000,20000):
            saved[q//2] = {label:dict(q=k,gap_turns=t.str(13)) for label,(t,k) in zip(("pi","e","both"),best)}
    return saved

def values(n,N,p,short):
    # Integer data are shared across both shifted experiments.
    def row(offset,n_tags):
        return [G.observation(arb(N+k)+offset,n,p) for k in range(n_tags)]
    data = row(0,2*n+2)
    def ratio(z):
        def det(r):
            if r==0: return acb(1)
            d = G.determinant([[z[i+j] for i in range(r)] for j in range(r)])
            if d is None or not abs(d)>0: raise ArithmeticError
            return d
        return det(n+1)/det(n)
    den = ratio(data)
    z=ratio(data[1:])/den
    if not short:
        return [z]+[ratio(row(offset,2*n+1))/den for offset in A]
    def interpolate(offset):
        # Cramer's rule. Each column uses the same extra n+1 observations.
        rhs=row(offset,n+1)
        H=[[data[i+j] for j in range(n+1)] for i in range(n+1)]
        d=G.determinant([r[:] for r in H])
        if d is None or not abs(d)>0: raise ArithmeticError
        out=acb(0)
        for k in range(n,-1,-1):
            D=G.determinant([[rhs[i] if j==k else H[i][j] for j in range(n+1)] for i in range(n+1)])
            if D is None: raise ArithmeticError
            out=z*out+D/d
        return out
    return [z]+[interpolate(a) for a in A]

def decode(z,N):
    # Select a local logarithm without using a root estimate.
    if z[0].real >= 0: s=1
    elif z[0].real < 0: s=-1
    else: raise ArithmeticError
    w=(s*z[0]).log() + (0 if s==1 else I*pi)
    # Every normalized observation here is off the cut. Code distances are circular.
    if any(not (y.real>0 or abs(y.imag)>0) for y in z[1:]): raise ArithmeticError
    turns = [(y.arg()-w.imag*x)/(2*pi) for x,y in zip(A,z[1:])]
    winners=[]
    for mask in ((0,),(1,),(0,1)):
        scores=[]
        for j in range(-N,N+1):
            parts=[distance(turns[i]-A[i]*j) for i in mask]
            cost=parts[0]
            for x in parts[1:]: cost=cost.max(x)
            scores.append((cost,j))
        b,k=min(scores,key=lambda pair:float(pair[0].upper()))
        if all(b < c for c,j in scores if j!=k): winners.append(k)
        else: winners.append(None)
    if winners[-1] is None: return s,winners,None
    return s,winners,((w+2*pi*I*winners[-1])/(-2*I)).exp()

def trial(n,N,p,short):
    out=dict(n=n,start=N,tag_count=4*n+4 if short else 6*n+4,relative_digits=p)
    try:
        z=values(n,N,p,short)
        out["odd_coordinates_nonzero"]=[bool(abs(z[0].imag*za.real)>0 or abs(z[0].real*za.imag)>0) for za in z[1:]]
        s,ks,u=decode(z,N)
    except ArithmeticError: return out
    out.update(chart_sign=s,winners=ks)
    if u is None: return out
    # Only the comparison and the observation enclosures use G.roots.
    err=abs(u-G.roots[n]).abs_upper()
    k=int((-err.log()/arb(10).log()).lower().floor().unique_fmpz())
    assert err < arb(10)**(-k)
    out["absolute_error_below_ten_to_minus"]=k
    return out

def cuts():
    done=[]
    for k in [-8,-1,0,7]:
        t=pi*(2*k+1)
        z=[acb(-1)]+[(I*a*t).exp() for a in A]
        s,ks,u=decode(z,8)
        assert s==-1 and ks==[k]*3
        assert abs(u-(-t/2).exp())<arb(10)**(-40)
        done.append(k)
    return done

if __name__=="__main__":
    cases=[(0,100,16),(1,100,40),(1,200,80),(2,400,160),(3,600,320),(4,800,320)]
    rows=[trial(*args,False) for args in cases]
    shorter=[trial(*args,True) for args in cases]
    print(json.dumps(dict(dps=ctx.dps,GridBalls_sha256=digest,negative_unit_test=cuts(),
                         rows=rows,interpolation=shorter,min_gap=separation()),indent=2))

