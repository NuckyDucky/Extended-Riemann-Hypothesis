"""Integer certificates for the discriminant -23 triangular prime test.

Standard Python only. L(z), U(z) enclose 10^18 log z. Float arithmetic is
never used for a decision. No external prime or zero data. No data file writes.
"""
from math import isqrt
from decimal import Decimal, localcontext

B=10**18
M=24

def ceil_div(a,b):
    return -((-a)//b)

def small_log(z,q):
    """For 1<=z/q<=2 use 2 atanh((z-q)/(z+q)) with outward rounding."""
    assert q<=z<=2*q
    a,b=z-q,z+q
    aa,bb=a*a,b*b
    l=B*a//b
    u=ceil_div(B*a,b)
    lo=hi=0
    for i in range(M):
        lo+=2*l//(2*i+1)
        hi+=ceil_div(2*u,2*i+1)
        l=l*aa//bb
        u=ceil_div(u*aa,bb)
    hi+=ceil_div(2*u*bb,(2*M+1)*(bb-aa))
    return lo,hi

L2,U2=small_log(2,1)

def ln(z):
    assert isinstance(z,int) and z>=1
    k=z.bit_length()-1
    l,u=small_log(z,1<<k)
    return k*L2+l,k*U2+u

def primes(limit):
    is_p=bytearray([1])*(limit+1)
    is_p[:2]=bytes(2)
    for p in range(2,isqrt(limit)+1):
        if is_p[p]:
            is_p[p*p::p]=bytes((limit-p*p)//p+1)
    return [i for i in range(2,limit+1) if is_p[i]]

def completely_split(p):
    """Test X^p = X mod (X^3-X-1,p); all three roots must be distinct."""
    if p==23: return False
    if p!=2 and pow(-23,(p-1)//2,p)!=1: return False
    a,b,c=1,0,0
    for digit in bin(p)[2:]:
        # square in F_p[X]/(X^3-X-1)
        u=2*b*c
        v=c*c
        a,b,c=(a*a+u)%p,(2*a*b+u+v)%p,(b*b+2*a*c+v)%p
        if digit=='1': a,b,c=c,(a+c)%p,b
    return (a,b,c)==(0,1,0)

def log_derivative(P):
    # gamma >= H_N - log(N+1), pi > 3.14. All constants rounded up in S.
    gamma=sum(B//j for j in range(1,1001))-ln(1001)[1]
    assert gamma>B//2 and U2<7*B//10
    log2pi=ln(157)[0]-ln(25)[1]
    cap=ceil_div(8*B,3)+ceil_div(3*ln(23)[1],2)-3*log2pi+3*(2*B-gamma-2*L2)
    split=[]
    for p in P:
        if p>1000: break
        roots=[u for u in range(p) if (u**3-u-1)%p==0]
        assert completely_split(p)==(len(roots)==3)
        if p==23:
            f,d=1,3
        else:
            f,d={3:(1,6),1:(2,6),0:(3,6)}[len(roots)]
        if f==1 and p!=23: split.append(p)
        # Subtract a lower enclosure of d log(p)/(p^(3f/2)-1).
        denom=isqrt(p**(3*f)*B*B)+1-B
        cap-=d*ln(p)[0]*B//denom
    print('Split primes below 1000:',split)
    print('Upper bound on completed log derivative at 3/2:',Decimal(cap)/B)
    assert 3*cap<4*B
    return cap

def check_segments(P,end=2500):
    mass=weighted=0
    i=n=0
    margin=None
    for k in range(4,end+1):
        X=k*k
        while i<len(P) and P[i]<=X:
            p=P[i]
            i+=1
            if completely_split(p):
                u=ln(p)[1]
                mass+=u
                weighted+=p*u
                n+=1
        # Upper log weights multiply X-p >= 0; the same u is used in both sums.
        upper=X*mass-weighted
        # 48 times the lower gap at k^2 minus the largest chord error for either neighbor.
        gap=4*B*k**3*(k-2)-48*upper-B*(2*k+1)**2
        assert gap>0, (k,gap)
        if margin is None or gap*margin[1]**3<margin[0]*k**3: margin=(gap,k)
    assert i==len(P)
    gap,k=margin
    print('Primes checked:',i,' completely split:',n)
    print('Square nodes:',end-3,' intervals:',end-4,' from 16 through',end*end)
    print('Smallest certified (gap minus chord allowance)/k^3 at a node:',
          Decimal(gap)/(48*B*k**3),' at k =',k)
    print('No split prime below 59, so the strict inequality also holds for 4<X<16.')

def main():
    if not __debug__: raise RuntimeError('Do not run with optimized assertions.')
    P=primes(50**4)
    with localcontext() as ctx:
        ctx.prec=24
        log_derivative(P)
        check_segments(P)
    print('PASS. Exact finite arithmetic. No assertion beyond 50^4 from the finite scan.')

if __name__=='__main__':main()
