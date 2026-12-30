"""Exact small checks of reciprocal extraction. No external packages."""
from math import comb, factorial, prod, lcm
from fractions import Fraction as F
from itertools import combinations


def top_weights(nodes):
    k = len(nodes)-1
    return [F(m**k)*prod(F(b,m-b) for b in nodes if b != m) for m in nodes]


def check(nodes,weights):
    k = len(nodes)-1
    got = [sum(w*F(-1,m)**i for m,w in zip(nodes,weights)) for i in range(k+1)]
    assert got == [0]*k+[1]
    assert sum(map(abs,weights)) >= factorial(k)


def noise(nodes):
    return sum(abs(w)/2**m for m,w in zip(nodes,top_weights(nodes)))


def P(x, k, a):
    # Ordinary generating function (1-z/a)^x /(1-a*z)^(x+1).
    return sum((-1)**j * comb(x,j)*comb(x+k-j,k-j)*a**(k-2*j) for j in range(k+1))


def geometric_average(values, t):
    # Exact normalized geometric moment of a polynomial of degree < len(values).
    out = 0
    len_at_start = len(values)
    while values:
        out += values[0]*(t/(1-t))**(len_at_start-len(values))
        values = [b-a for a,b in zip(values,values[1:])]
    return out


def unit_check(k,ell):
    common = 12**ell * factorial(k)
    # Every encoded turn word gives the same magnitudes at every physical coordinate.
    for m in range(1,k+2):
        coeff = [1]
        for h in range(1,k+2):
            if h == m:
                continue
            coeff = [a+h*b for a,b in zip(coeff+[0],[0]+coeff)]
        sign = (-1)**(k+1-m)
        dual = [F(sign*comb(k,m-1)*a,common) for a in coeff]
        assert all((a*common).denominator == 1 for a in dual)
        for n in range(1,k+2):
            got = sum(y*(-1)**j*n**(k-j) for j,y in enumerate(dual))
            assert got == F(int(m==n),12**ell)
        if m == 1:
            assert abs(dual[0]) == F(1,common)
        if m == k+1:
            assert abs(dual[-1])*m**k*common == factorial(k)*m**k
    if k == 7:
        print("k=7 ell=3 common denominator",common,
              "unscaled column denominator",lcm(*range(1,k+2))**k)


if __name__ == "__main__":
    for k in range(10):
        unit_check(k,3)
        nodes = list(range(1,k+2))
        w = top_weights(nodes)
        check(nodes,w)
        assert w == [(-1)**(k+1-m)*comb(k+1,m)*m**k for m in nodes]
        if k == 7:
            print("k=7 reciprocal top row",list(map(int,w)),
                  "norm",sum(map(abs,w)))
        nodes = list(range(11,12+k))
        w = top_weights(nodes)
        check(nodes,w)
        assert w == [(-1)**(k-j)*comb(m-1,j)*comb(nodes[-1],m)*m**k
                     for j,m in enumerate(nodes)]
    for a in (F(1,2),F(3,5)):
        d=1/a-a
        for j in range(7):
            for x in range(14):
                assert (j+1)*P(x,j+1,a) == (-d*x+a+(a+1/a)*j)*P(x,j,a) - (j*P(x,j-1,a) if j else 0)
            for k in range(7):
                len_at_start=j+k+1
                assert geometric_average([P(x,k,a)*P(x,j,a) for x in range(len_at_start)],a*a)==int(j==k)
    print("20 top rows and 98 orthogonality identities passed")
    for k,N in ((2,12),(3,17),(4,21)):
        nodes = tuple(range(N-k,N+1))
        best,choice = min((noise(q),q) for q in combinations(range(1,N+1),k+1))
        print("k",k,"N",N,"consecutive noise",noise(nodes),
              "best exact subset",choice,"noise",best)
