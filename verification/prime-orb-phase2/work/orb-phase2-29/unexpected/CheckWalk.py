"""Exact checks of cyclic observation counterexamples. Standard Python only.
Replace T by 2T to keep every real component in Z[sqrt(3)]."""
from itertools import product
from typing import NamedTuple


class R(NamedTuple):
    a: int
    b: int = 0

    def __add__(u, v):
        return R(u.a + v.a, u.b + v.b)

    def __neg__(u):
        return R(-u.a, -u.b)

    def __sub__(u, v):
        return u + (-v)

    def __mul__(u, v):
        return R(u.a*v.a + 3*u.b*v.b, u.a*v.b + u.b*v.a)


class H(NamedTuple):
    r: R = R(0)
    i: R = R(0)
    j: R = R(0)
    k: R = R(0)

    def __mul__(u, v):
        a,b,c,d = u
        w,x,y,z = v
        return H(a*w-b*x-c*y-d*z, a*x+b*w+c*z-d*y,
                 a*y-b*z+c*w+d*x, a*z+b*y-c*x+d*w)

    def __add__(u, v):
        return H(*(x+y for x,y in zip(u,v)))

    def __neg__(u):
        return H(*(-x for x in u))


def cycle(samples):
    edges = []
    for x,y in samples:
        a = H(i=R(2*x))
        c = H(j=R(0,y), k=R(abs(y)))
        edges.extend((a,c,-a,-c))
    return edges


def coeff(edges, cap):
    p = [H(R(1))] + [H()]*cap
    for z in edges:
        for k in range(cap,0,-1):
            p[k] = p[k] + p[k-1]*z
    return p


def compare(name, left, right, step, first):
    assert len(left) == len(right) and left != right
    a,b = cycle(left),cycle(right)
    witnesses = []
    for r in range(0,len(a),step):
        p = coeff(a[r:]+a[:r],first)
        q = coeff(b[r:]+b[:r],first)
        assert p[:first] == q[:first]
        if p[first] != q[first]:
            witnesses.append((r,p[first]+(-q[first])))
    assert witnesses
    print(name, "first different degree", first, "edge index and difference", witnesses[0])


if __name__ == "__main__":
    for x,y in product(range(-2,3),repeat=2):
        p = coeff(cycle([(x,y)]),3)
        assert p[1] == H()
        assert p[2] == H(R(4*(x*x+y*y)),R(0),R(-4*x*abs(y)),R(0,4*x*y))
        assert p[3] == H(R(0),R(16*x*y*y),R(0,-8*x*x*y),R(-8*x*x*abs(y)))
    print("25 single rectangles agree with the quadratic and cubic expansions")
    compare("all corners, opposing signs", [(1,1),(1,-1),(1,2),(1,-2)],[(1,-1),(1,1),(1,2),(1,-2)],1,4)
    # Include a common anchor to exclude a cyclic relabeling.
    pair = lambda y: [(1,y),(-1,y)]
    compare("all corners, zero mixed totals", pair(1)+pair(2)+pair(3),
            pair(2)+pair(1)+pair(3),1,5)
    row = lambda ys: [(1,y) for y in ys]
    compare("only complete rectangles", row([1,2,2,1,4,4]),row([2,1,1,2,4,4]),4,7)
    a,b = [1,8,10,17],[2,5,13,16]
    assert all(sum(x**k for x in a) == sum(x**k for x in b) for k in range(4))
    unequal = lambda c: [(x,1 if x in c else 2) for x in sorted(a+b)]
    compare("distinct x, complete rectangles", unequal(a),unequal(b),4,5)
    h = [5,-10,10,-5,1]
    assert all(sum(x**k*d for x,d in enumerate(h,1)) == 0 for k in range(1,5))
    print("moments 1 through 4 vanish for the stability example")
    # Fixed original calibration plus horizontal doubling in the sample list.
    cal = [(1,1),(1,-1)]
    trials = 0
    for gs in product((-1,0,1),repeat=2):
        for fs in product(range(-2,3),repeat=2):
            L = sum(g*abs(f) for g,f in zip(gs,fs))
            F = sum(g*f for g,f in zip(gs,fs))
            if F != 0 and min(gs)<0:
                continue
            edges = cycle([(2*g,f) for g,f in zip(gs,fs)]+cal)
            obs = [coeff(edges[k:]+edges[:k],4) for k in (0,4,8)]
            assert obs[0][2].j == R(-8*(L+1)) and obs[0][2].k == R(0,8*F)
            for i,(g,f) in enumerate(zip(gs,fs)):
                d = obs[i][4].i-obs[i+1][4].i
                score = g*((L+1)*f-F*abs(f))
                assert d == R(0,128*score)
                sign = (score>0)-(score<0)
                den = L+1-sign*F
                assert den != 0 and score == den*g*f
            trials += 1
    print(trials, "integer examples verify calibrated recovery after doubling")
    g = [-1,-1,-1,-1,1,1]
    f,h = [1,-1,-1,1,1,-1],[-1,1,1,-1,1,-1]
    compare("undoubled single calibration, complete cuts",
            list(zip(g,f))+cal,list(zip(g,h))+cal,4,6)
