"""Rouche chains for the full Dottie spectral sum around index 140085."""
from functools import lru_cache
from pathlib import Path
from DottiePair import arb as A, acb as Z, PI, modes, bracket, ctx, flint
import hashlib
import json
import sys

if not __debug__:
    raise RuntimeError("Run without -O. Every assertion must execute.")
HERE = Path(__file__).resolve()
K = 140085
U = Z(0, 2*PI*K)
C = 2_000_000
S = 2**44
QC = "0.127481093887340180627853125479"
EPS = A("1e-20")
TAIL = A("1e-140")
LO, HI = -4*S, 4*S


def q(n):
    return A(QC) + A(n)/(S*C)


def entropy(r):
    return -r*r.log()-(1-r)*(1-r).log()


def dlog(w, e, a):
    return -e/(2*a*(w.sin()+e*a))


def uniform():
    """Uniform angle, derivative and absolute tail bounds over every path disk."""
    Q = q(LO).union(q(HI))
    d0, B0 = modes(A(QC), 3, 175)
    a = Q.sqrt()
    assert A("0.12") < Q < A("0.14")
    assert a.asin() + (1-Q).sqrt()/a < PI
    h = A("0.0002")
    dl, dr = d0-h, d0+h
    assert a*dl - dl.cos() < 0 < a*dr - dr.cos()
    d = dl.union(dr)
    B, deriv = [], []

    for n, z in enumerate(B0, 1):
        y0 = (d0*(z/2).exp()).imag
        def phase(y):
            v = a*y/y.sinh()
            return v.asin() + y.cosh()*(1-v*v).sqrt()/a - n*PI
        assert 0 < y0-h and phase(y0-h) < 0 < phase(y0+h)
        y = (y0-h).union(y0+h)
        x = n*PI - (a*y/y.sinh()).asin()
        u = Z(x, y)
        B.append(2*(u/d).log())
        deriv.append(2*(dlog(u, (-1)**n, a)-dlog(d, 1, a)))
        if n == 2:
            assert y*y.tanh() > 1
    r = B[0]/B[1]
    D = (deriv[0]-r*deriv[1])/B[1]
    assert abs(D) < 3 and D.imag > 2
    assert 0 < r.real < 1
    assert 2*PI*(K-1)*D.imag > abs(((1-r)/r).log()*D)
    w = A(0, 16)
    s = (U + Z(w, w))/B[1]
    assert s.real > 34000 and s.imag > 0
    p, X = 2*s.real, A(5)/2
    bound = 2*(s.imag*B[2].imag).exp()*(d/(PI*X))**p*(1+X/(p-1))
    for z in B[:2]:
        bound += (-s.real*z.real-s.imag*z.imag).exp()
    assert bound.abs_upper() < A("4e-14590") < TAIL
    return dict(s=str(s), derivative=str(D), tail_upper=bound.abs_upper().str(13))


def rounding():
    """Recompute both predictions without using the chain or saved route values."""
    def r0(x):
        _, (u,v) = modes(x, 2, 171)
        return u/v
    # Simplicity and monotonicity on the entire q interval are checked in uniform().
    qs = bracket(lambda x: r0(x).imag, q(LO), q(HI), 92)
    d, (u,v) = modes(qs, 2, 101)
    r = u/v
    a = qs.sqrt()
    def D(t, e):
        return 2*(dlog(d*(t/2).exp(), e, a)-dlog(d, 1, a))
    dp = (D(u,-1)-r*D(v,1))/v
    alpha = r.real
    delta = dp.real/dp.imag*entropy(alpha)/(2*PI)
    rows = []
    for k in (K-1,K,K+1):
        def diff(x):
            z = r0(x)
            return 2*PI*k*z.imag-entropy(z).real
        qc = bracket(diff, q(LO), q(HI), 92)
        if k == K:
            assert abs(qc-A(QC)) < A("1e-30")
        z = modes(qc, 2, 101)[1]
        t = z[0]/z[1]
        x = k*alpha+delta
        y = k*t.real+entropy(t).imag/(2*PI)
        labels = [int((v+A(1)/2).floor().unique_fmpz()) for v in (x,y)]
        rows.append(dict(k=k, crossing=qc.str(32), linear=x.str(18),
                         entropy=y.str(18), labels=labels))
    assert [a["labels"] for a in rows] == [[74277,74277],[74277,74278],[74278,74278]]
    return rows


@lru_cache(maxsize=None)
def ratio(n):
    _, B = modes(q(n), 2, 170)
    return B[0]/B[1]


def value(w, r):
    a = (-r*(U+w)).exp()
    b = (-w).exp()
    return 1+a+b, -r*a-b, a, b


def disk(w, r, radius):
    assert abs(w)+radius < 16
    f, D, a, b = value(w, r)
    L = abs(a)*(abs(r)*radius).exp()
    M = L*abs(r)**2 + abs(b)*radius.exp()
    cost = abs(f) + radius**2*M/2 + TAIL
    return radius*abs(D), cost, L


def find(n, guess):
    r = ratio(n)
    w = guess
    for _ in range(14):
        f,D,_,_ = value(w, r)
        w = (w - f/D).mid()
    xy = [v.str(34, radius=False) for v in (w.real, w.imag)]
    # The stored decimal point itself is certified.
    w = Z(*map(A, xy))
    linear, cost, _ = disk(w, r, EPS)
    assert cost < linear/2, (n, xy)
    return w, xy


def endpoints(w, n, incoming):
    r = ratio(n)
    if n == LO:
        rad = A("0.1")
        center = Z(0, -PI if incoming == K-1 else PI)
        scale = A(1)
        error = abs((-r*(U+center)).exp())*(abs(r)*rad).exp()+TAIL
        edge, label = "02", incoming
    else:
        assert n == HI
        rad = A("0.01")
        assert abs(w.real) > 1
        right = w.real > 0
        edge = "01" if right else "12"
        v = r if right else 1-r
        label = int(((v*(U+w)).imag/(2*PI)).floor().unique_fmpz())
        center = Z(0, (2*label+1)*PI)/v-U
        scale = abs(v)
        error = ((-center.real+rad).exp()+TAIL if right else
                 (center.real+rad).exp()*(1+TAIL))
    p = scale*rad
    assert abs(center)+rad < 16 and abs(w-center)+EPS < rad
    assert error + p*p*p.exp()/2 < p
    return dict(edge=edge, label=label, center=center.str(24), radius=rad.str(5),
                perturbation=error.str(13), linear=p.str(13))


def chain(j):
    n = LO
    w, xy = find(n, Z(0, -PI if j == K-1 else PI))
    start = endpoints(w, n, j)
    seq = []
    while n < HI:
        r = ratio(n)
        f,D,a,b = value(w, r)
        candidate = A("0.45")*abs(D)/(abs(b)+abs(a)*abs(r)**2+2*abs(D))
        ri = int((candidate*S).floor().unique_fmpz())
        rho = A(ri)/S
        assert EPS < rho
        linear, cost, L = disk(w, r, rho)
        assert cost < linear
        omega = 3*(abs(U+w)+rho)
        room = ((linear-cost)/L+1).log()/omega
        jump = int((A("0.75")*room*S*C).floor().unique_fmpz())
        end = min(n+jump, HI)
        if n < 0:
            end = min(end, 0)
        assert n < end
        step = A(end-n)/(S*C)
        assert cost+L*((omega*step).exp()-1) < linear
        new, pair = find(end, w)
        assert abs(new-w)+EPS < rho
        seq.append([n, *xy, ri])
        n, w, xy = end, new, pair
        assert len(seq) < 5000
    stop = endpoints(w, n, j)
    mid = next(row for row in seq if row[0] == 0)
    print(j, len(seq), mid, stop, flush=True)
    return dict(incoming=start, outgoing=stop, knot_at_center=mid,
                segments=len(seq), min_step=min(b[0]-a[0] for a,b in
                zip(seq, seq[1:]+[[HI]])), min_radius_units=min(v[3] for v in seq),
                knots=seq+[[HI, *xy]])


def verify(paths):
    """Check stored disks only. No adaptive choices and no Newton iterations."""
    assert len(paths) == 2
    coverage = []
    mids = []
    for p, j, target in zip(paths, (K-1, K), (("01",74277), ("12",65807))):
        rows = p["knots"]
        assert rows[0][0] == LO and rows[-1][0] == HI
        assert p["segments"] == len(rows)-1
        points = []
        for row in rows:
            n, x, y = row[:3]
            assert type(n) is int and LO <= n <= HI
            w = Z(A(x),A(y))
            d,f,_ = disk(w, ratio(n), EPS)
            assert f < d
            points.append(w)
            if n == 0:
                assert p["knot_at_center"] == row
                mids.append(w)
        start = endpoints(points[0],LO,j)
        end = endpoints(points[-1],HI,j)
        assert (end["edge"], end["label"]) == target
        assert p["incoming"] == start and p["outgoing"] == end
        spans = []
        for k,row in enumerate(rows[:-1]):
            n, x, y, b = row
            m = rows[k+1][0]
            assert n < m and type(b) is int
            rho = A(b)/S
            w = points[k]
            assert EPS < rho and abs(w-points[k+1])+EPS < rho
            d,f,L = disk(w,ratio(n),rho)
            e = 3*(abs(U+w)+rho)*(m-n)/(S*C)
            assert f+L*(e.exp()-1) < d
            spans.append((n,m,w,rho))
        coverage.append(spans)
    # Separate the two zeros for every common q, including both endpoints.
    for n,m,w,rho in coverage[0]:
        for l,k,z,sigma in coverage[1]:
            if n <= k and l <= m:
                assert abs(w-z)-rho-sigma > A("0.00155")
    assert len(mids) == 2 and abs(mids[0]-mids[1])+2*EPS < A("0.00185")
    print("Certified", [len(a) for a in coverage], "disks, both endpoints and separation.")


def main():
    test = uniform()
    print(test, flush=True)
    tau = [(2*PI*K*ratio(n).imag) for n in (LO, 0, HI)]
    assert tau[0] < -3 and tau[-1] > 4
    labels = rounding()
    sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
    data = dict(precision=ctx.prec, flint=flint.__version__, K=K, C=C, S=S,
               qc=QC, tau=[v.str(20) for v in tau], uniform=test, predictions=labels,
               hashes={p.name:sha(p) for p in (HERE,HERE.with_name("DottiePair.py"))})
    path = HERE.with_suffix(".json")
    if sys.argv[1:] == ["--verify"]:
        saved = json.loads(path.read_text(encoding="utf8"))
        paths = saved.pop("paths")
        assert saved == data
        verify(paths)
    else:
        assert not sys.argv[1:]
        data["paths"] = [chain(j) for j in (K-1, K)]
        verify(data["paths"])
        path.write_text(json.dumps(data,separators=(",",":"))+"\n",encoding="utf8")


if __name__ == "__main__":
    main()
