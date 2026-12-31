"""Mass via finite norm counts and divisor sums, without classification of primes."""
import hashlib, json, math, pathlib, time

def check(N=250000):
    t=time.perf_counter()
    r=math.isqrt(2*N)
    A=[0]*(N+1)
    B=A.copy()
    for y in range(-r,r+1):
        for x in range(-r,r+1):
            a=x*x+x*y+6*y*y
            b=2*x*x+x*y+3*y*y
            if a<=N: A[a]+=1
            if b<=N: B[b]+=1
    residues={i*i%23 for i in range(1,23)}
    e=[(0 if i%23==0 else 1 if i%23 in residues else -1) for i in range(N+1)]
    m=[0]*(N+1)
    for d in range(1,N+1):
        for n in range(d,N+1,d):m[n]+=e[d]
    for n in range(1,N+1):
        assert A[n]+2*B[n] == 2*m[n],(n,A[n],B[n],m[n])
    return dict(checks=N,radius=r,positive_mass=sum(x>0 for x in m),max_mass=max(m),
        seconds=time.perf_counter()-t,sha256=hashlib.sha256(pathlib.Path(__file__).read_bytes()).hexdigest())

if __name__=='__main__':print(json.dumps(check(),indent=2))
