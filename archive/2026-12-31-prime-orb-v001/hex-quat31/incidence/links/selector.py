"""Independent conductor vs ordered branch root counts. Run with python -B."""
from math import isqrt, prod
if not __debug__:
    raise RuntimeError("assertions required")
S = [(41,32),(457,109),(1414835497,516876951)]
def read(m,n):
    return prod((lambda x: -1 if x==q-1 else x)(pow(m+n*r,(q-1)//2,q)) for q,r in S)
def test(p):
    assert all(p%i for i in range(2,isqrt(p)+1))
    (m,n), = [(a,isqrt(p-a*a)) for a in range(1,isqrt(p//2)+1)
              if isqrt(p-a*a)**2 == p-a*a]
    pair = []
    for b in (n,-n):
        r = -m*pow(b,-1,p)%p
        assert (r*r+1)%p == 0
        s = sum(((310+930*r)*x*x+(-579-366*r)*x+277-1318*r)%p == 0 for x in range(p))-1
        assert s == read(m,b) == read(-b,m) == read(-m,-b) == read(b,-m)
        assert (4*m*b*(m*m-b*b)<0) == (b>0)
        pair.append(s)
    print(p,m,n,pair)
for d in (25,-11,-83,-131,-5,13,-53,19,-35,21,-15,-69,-3,123,-39,-117,45,-9,175):
    test(8+2*d+3*d*d)
for p in (13,37,41,457):
    test(p)
