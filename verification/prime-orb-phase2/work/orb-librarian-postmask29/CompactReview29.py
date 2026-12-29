from CompactSlice29 import D, I, J, e, facepair, matrix, product, rank
from math import gcd
from functools import reduce
def build(x,y):
    base=[facepair(e(i),e(0),e(0),e(1)) for i in D]
    base += [facepair(e(0),e(0,2)),facepair(e(0,1),e(0),e(0),e(3))]
    for i,j,k in ((1,2,3),(2,3,1),(3,1,2)):
        base += [facepair(e(i),e(i,j),e(i),e(i)),facepair(e(i),e(k))]
    terms = [top+facepair(J,J) for top in base]
    for i in I:
        terms.append(facepair(J,J,e(i),e(i))+facepair(tuple(u[i-1] for u in x),J,J,tuple(u[i-1] for u in y)))
    terms.append(facepair(e(0),e(0))+facepair(e(1),e(1)))
    return terms
def cols(terms):
    M = [(matrix(t[:2]),matrix(t[2:])) for t in terms]
    return [tuple(a[i]*b[j] for a,b in M) for i,j in product(range(16),repeat=2)]
def fails(c):
    norm=[tuple(x//reduce(gcd,v) for x in v) for v in c]
    return [(i//17,j) for i in range(0,256,17) for j in range(256) if i!=j and norm[i]==norm[j]]
x=((0,1,1),(1,0,1),(1,1,0),(1,1,1))
y=((1,0,0),(0,1,0),(0,0,1),(1,1,1))
t=build(x,y)
for i,j in [(0,0),(6,1),(8,2)]:
 t[i]=t[i][:2]+facepair(J,J,e(j),e(j))
t[10]=t[10][:2]+facepair(J,J,e(3),e(2))
c=cols(t)

if not __debug__: raise SystemExit("Assertions required")
pts=list(product(D,repeat=4))
assert all(any(v) for v in c) and not fails(c)
tops=[matrix(a[:2]) for a in t]
assert [rank(tops[:n]) for n in (15,16)]==[15,16]
assert [rank([a[::4]+a[:4] for a in tops[:n]]) for n in (15,16)]==[6,7]
assert rank(zip(*c))==16
for n,(f,g,h,k) in enumerate(t):
    assert all(v in (0,1) for face in t[n] for vec in face for v in vec)
    assert any(vec[1] for vec in h)
    for col,(a,b,u,v) in zip(c,pts):
        total=0
        for i,j in product(range(2),repeat=2):
            left=k[i][v]*f[j][a]
            right=g[j][b]*h[i][u]
            if n==15: assert (u or not right) and (v or not left)
            total+=left*right
        assert total==col[n]
for i in D:
    for a in product(D,repeat=3):
        assert rank([c[pts.index(a[:i]+(u,)+a[i:])] for u in D])==4
assert [min(16-4*n+n*m*(m+1)+m*m for n in range(5)) for m in range(1,5)]==[9,20,25,32]

witness=[((1,2,1,2),1),((1,1,0,3),-1),((1,2,2,1),1)]
assert all(sum(s*c[pts.index(p)][n] for p,s in witness)==0 for n in range(16))
assert sum(s for (a,b,u,v),s in witness if a==u and b==v)==1
print("PASS ranks 15/16 and 6/7, 256 slices, 4080 diagonal comparisons, minimum support 3")
