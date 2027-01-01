"""Python 3.9+, standard library. Recompute the opening example by lattice enumeration."""
from math import isqrt
from array import array

m = 630651
N = 2*m
prime = bytearray([1]) * (N+1)
prime[0:2] = bytes(2)
for p in range(2, isqrt(N)+1):
    if prime[p]:
        prime[p*p::p] = bytes(N//p-p+1)

def counts(a,h,c):
    # 4a Q = (2ax+hy)^2 + (4ac-h^2)y^2
    D = 4*a*c-h*h
    out = array("i",[0])*(N+1)
    Y = isqrt(4*a*N//D)
    for y in range(-Y,Y+1):
        L = isqrt(4*a*N-D*y*y)
        for t in range(-L+(L+h*y)%(2*a),L+1,2*a):
            n = (t*t+D*y*y)//(4*a)
            out[n] += 1
    return out

def difference(F,G):
    x,y = counts(*F),counts(*G)
    return array("i",(a-b for a,b in zip(x,y)))

r = difference((1,1,6),(2,1,3))
r92 = difference((1,0,23),(3,2,8))
r207 = difference((1,1,52),(4,1,13))
for n in range(1,N+1):
    if n%2:
        assert r92[n] == r[n]
    if n%3:
        assert r207[n] == (r[n] if n%3==1 else 0)
B = [0,0,0]
D = 0
for p in range(m+1,N+1):
    if prime[p]:
        assert r[p] in (-2,0,4)
        b = r[p]//2
        D += b*b
        B[p%3] += b
x,y = B[1:]
result = x,y,D,(x+y)**2-D,x*x+y*y-D,-2*x*y
assert result == (-137,169,45868,-44844,1462,46306)
print("B1 B2 diagonal C92 C207 doubled", *result)
