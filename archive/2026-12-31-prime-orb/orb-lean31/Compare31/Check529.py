"""Independent exhaustive computations in three rings and the six signed actions.
The last comparison uses integer coordinate pairs (a,b) for a+bT.
Run with Python 3.11 or newer. No external packages.
"""
import itertools,cmath,math,json
from pathlib import Path
def enumerate_ring(name,zero,one,elems,add,mul,neg):
    def polynomial(x,k):
        y=one
        for _ in range(k): y=mul(y,x)
        return add(add(y,neg(x)),neg(one) if k==3 else one)
    out={'size':len(elems),'cubic':[x for x in elems if polynomial(x,3)==zero],
         'sixth':[x for x in elems if polynomial(x,2)==zero]}
    assert len(set(elems))==529
    return out

def quadratic(a,b):
    # T^2 = a + bT
    add=lambda x,y:((x[0]+y[0])%23,(x[1]+y[1])%23)
    mul=lambda x,y:((x[0]*y[0]+a*x[1]*y[1])%23,
                    (x[0]*y[1]+x[1]*y[0]+b*x[1]*y[1])%23)
    neg=lambda x:(-x[0]%23,-x[1]%23)
    return enumerate_ring('quadratic',(0,0),(1,0),list(itertools.product(range(23),repeat=2)),add,mul,neg)
def run():
    data={'integers':enumerate_ring('integers',0,1,list(range(529)),lambda x,y:(x+y)%529,
                        lambda x,y:x*y%529,lambda x:-x%529),
          'field':quadratic(-1,1),'dual':quadratic(0,0),'omega':quadratic(-6,1)}
    assert all((x*x-x+1)%23 for x in range(23))
    assert data['integers']['cubic']==[348]
    assert data['field']['cubic']==[(3,0),(10,0)]
    assert data['field']['sixth']==[(0,1),(1,22)]
    assert data['dual']['cubic']==[(3,0)]+[(10,k) for k in range(23)]
    assert [(3,0)]+[(10,k) for k in range(23)]==sorted(((a+12*b)%23,12*b%23) for a,b in data['omega']['cubic'])
    assert all(not data[r]['sixth'] for r in ('dual','omega','integers'))
    def V(a,b):
        return ((3-10)**2*(a-b))%23
    assert [(a,b) for a,b in itertools.product(range(23),repeat=2)
            if (a+b)%23==0 and V(a,b)==1]==[(4,19)]
    j=(1+1j*math.sqrt(3))/2
    u,v=[((9+s*math.sqrt(69))/18)**(1/3) for s in (1,-1)]
    x,y,z=u+v,j**2*u+j**4*v,j**4*u+j**2*v
    assert max(abs(t**3-t-1) for t in (x,y,z))<1e-12
    assert abs((x-y)*(x-z)*(y-z)-1j*math.sqrt(23))<1e-12
    data['complex_numeric']={'roots':[[t.real,t.imag] for t in (x,y,z)],'D':-23}
    actions=[]
    for p in itertools.permutations(range(3)):
        a=[[1,0],[0,1],[-1,-1]]
        (x,y),(z,t)=[[-v for v in a[p.index(i)]] for i in (0,1)]
        trace=x+t
        turn=2-x*x-t*t-2*y*z
        assert (trace,turn)==(1-sum(p[k]==k for k in range(3)),3-sum(p[p[k]]==k for k in range(3)))
        actions.append([p,trace,turn])
    data['signed_actions']=actions
    prime=lambda n:n>1 and all(n%d for d in range(2,math.isqrt(n)+1))
    primes=[p for p in range(2,61) if prime(p)]
    cells=[]
    for k in range(1,61):
        support=[p for p in primes if k//2<p<=k]
        marks={p:1-sum((r**3-r-1)%p==0 for r in range(p)) for p in support}
        score=sum(m*math.log(p) for p,m in marks.items())
        old=sum(m*math.log(p) for p,m in marks.items() if p!=23)
        turns=lambda p:(2+marks[p])*marks[p]**2*(p-1)/p**2*math.log(p)
        old_T=sum(turns(p) for p in support if p!=23)
        new_T=sum(turns(p) for p in support)
        assert abs((score-old)+math.log(23)*(23<=k<46))<1e-13
        assert abs(new_T-old_T-22*math.log(23)/529*(23<=k<46))<1e-13
        cells.append([k,support,old,score,old_T,new_T])
    assert all(row[1]==[13,17,19,23] and row[2]>0>row[3] for row in cells[22:25])
    data['cells']=cells
    return data
if __name__=='__main__':
    print(json.dumps(run(),indent=1))
