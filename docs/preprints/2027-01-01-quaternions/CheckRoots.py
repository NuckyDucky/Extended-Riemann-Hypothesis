"""Check the finite data by polynomial gcd over each prime field, using Python integers."""
from math import isqrt
from collections import Counter

M = 630651
N = 2 * M
limit = 2**20
def primes(n):
    flags = bytearray([1])*(n+1)
    for p in range(2,isqrt(n)+1):
        if flags[p]:
            flags[p*p::p] = bytes(n//p-p+1)
    return (p for p in range(2,n+1) if flags[p])

def roots(p):
    # In F_p[X]/(X^3-X-1), X^3=X+1 and X^4=X^2+X.
    a,b,c = 1,0,0
    for bit in bin(p)[2:]:
        a,b,c = (a*a+2*b*c)%p, (2*b*(a+c)+c*c)%p, (2*a*c+b*b+c*c)%p
        if bit=='1':
            a,b,c = c,(a+c)%p,b
    f = [p-1,p-1,0,1]
    g = [a,(b-1)%p,c]
    while g and g[-1]==0:
        g.pop()
    while g:
        inv=pow(g[-1],-1,p)
        while len(f)>=len(g):
            shift=len(f)-len(g)
            v=f[-1]*inv%p
            for i,t in enumerate(g):
                f[i+shift]=(f[i+shift]-v*t)%p
            while f and f[-1]==0:
                f.pop()
        f,g=g,f
    return len(f)-1

rows=Counter()
B=[0,0,0]
D=0
classes=[]
for p in primes(N):
    n=roots(p)
    assert (p==23 and n==2) or (p!=23 and n in (0,1,3))
    if 75<p<=150 and p%3==1 and n==0:
        classes.append(p)
    q=p
    while q<=limit:
        rows[n]+=1
        q*=p
    if p>M:
        B[p%3]+=n-1
        D+=(n-1)**2
assert classes==[127,139]
assert rows==Counter({0:27412,1:41206,2:4,3:13645}),rows
x,y=B[1:]
ans=x,y,D,(x+y)**2-D,x*x+y*y-D,-2*x*y
assert ans==(-137,169,45868,-44844,1462,46306),ans
print('Prime powers sorted by the number of roots of the underlying prime',sorted(rows.items()))
print('Total, unramified, ramified',sum(rows.values()),sum(rows.values())-rows[2],rows[2])
print('B1 B2 diagonal C92 C207 doubled',*ans)
