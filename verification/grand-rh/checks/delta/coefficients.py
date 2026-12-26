"""Exact Delta coefficients. Only numpy and the Python standard library are needed."""
import hashlib, math, sys
from pathlib import Path
import numpy as np

ROOT = Path(__file__).resolve().parent
MODULI = [998244353,469762049,1224736769,167772161] # primitive root 3
N = 1 << 20

def jacobi_power(N, p):
    # Delta/q is the eighth power of sum (-1)^j(2j+1) q^(j(j+1)/2).
    # Pad to length 8N to exclude all cyclic wraparound.
    n = 8*N
    assert n & (n-1) == 0 and (p-1)%n == 0 and (p-1)**2 < 2**63
    omega = pow(11 if p==754974721 else 3,(p-1)//n,p)
    assert pow(omega,n//2,p) == p-1
    a = np.zeros(n,dtype=np.int64)
    j = 0
    while j*(j+1)//2 < N:
        a[j*(j+1)//2] = (-1)**j*(2*j+1) % p
        j += 1
    # Decimation in frequency, pointwise eighth power, inverse in time.
    for inv in (False,True):
        w = np.empty(n//2,dtype=np.int64)
        w[0] = 1
        k = 1
        while k<n//2:
            w[k:2*k] = w[:k]*pow(omega,-k if inv else k,p)%p
            k *= 2
        k = 1 if inv else n//2
        while 1<=k<=n//2:
            view = a.reshape(-1,2*k)
            l,r = view[:,:k],view[:,k:]
            v = w[::n//(2*k)]
            if inv:
                r[:] = (r*v)%p
            t = l-r
            l += r
            l[l>=p] -= p
            r[:] = t%p if inv else (t*v)%p
            k = k*2 if inv else k//2
        if not inv:
            for _ in range(3):
                a *= a
                a %= p
    return a[:N]*pow(n,-1,p)%p

def compute(N):
    # |tau(n)| <= d(n)n^(11/2) by Deligne and Hecke. The sharper d(n) bound
    # is useful for CRT over all n, so use a fifth modulus when needed.
    primes = MODULI.copy()
    if math.prod(primes)**2 <= 16*N**12:
        primes.append(754974721)  # has primitive root 11, accounted for above
    assert math.prod(primes)**2 > 16*N**12 # d(n) <= 2 sqrt(n)
    x = np.zeros(N,dtype=object)
    M = 1
    for p in primes:
        a = jacobi_power(N,p)
        x += M*((a.astype(object)-x)*pow(M,-1,p)%p)
        M *= p
        print('CRT',p,'done',flush=True)
    x[x>M//2] -= M
    return [0] + x.tolist()

def check(tau):
    # Independent q d/dq log Delta = E2 recurrence on a prefix.
    length = min(1024,len(tau)-1)
    sigma = [0]*(length+1)
    for i in range(1,len(sigma)):
        for j in range(i,len(sigma),i): sigma[j] += i
    assert tau[1]==1
    for n in range(2,length+1):
        assert (n-1)*tau[n] == -24*sum(sigma[j]*tau[n-j] for j in range(1,n))
    assert tau[:8] == [0,1,-24,252,-1472,4830,-6048,-16744]

if __name__=='__main__':
    n = int(sys.argv[1]) if len(sys.argv)>1 else N
    t = compute(n)
    check(t)
    out = ROOT/f'tau-{n}.txt'
    data = ('\n'.join(map(str,t))+'\n').encode()
    out.write_bytes(data)
    print('n=0..',n, 'sha256',hashlib.sha256(data).hexdigest())
