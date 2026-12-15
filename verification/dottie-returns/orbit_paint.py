"""Paint the limiting cycles. Interval decisions are made before rounding for display."""
import itertools
from flint import acb, arb, ctx
from interval_replay import verify, records, xs, ys

def require(ok, explanation):
    if not ok:
        raise ArithmeticError(explanation)

def qmul(u,v):
    a,b,c,d=u
    e,f,g,h=v
    return a*e-b*f-c*g-d*h,a*f+b*e+c*h-d*g,a*g-b*h+c*e+d*f,a*h+b*g-c*f+d*e

def word(directions):
    # Real part of the ordered product of (1+H i H*/|H|²)/sqrt(2).
    # Cyclically shifting the factors leaves this scalar unchanged.
    q=(arb(1),arb(0),arb(0),arb(0))
    for x,y,z in directions:
        q=qmul(q,(arb(1),x,y,z))
    return q[0]/(arb(2).sqrt()**len(directions))

def paint(L,P,Q):
    # The two complex components of H are u and conjugate(v).
    u=-acb(0,1)*L*(P+Q)/2
    v=L*(Q-P)/2
    s=abs(u)**2+abs(v)**2
    r=2*u*v.conjugate()/s
    return ((abs(u)**2-abs(v)**2)/s,r.imag,-r.real),u

def ray(K,n,bits):
    eps=arb(2)**(12-bits)
    z=acb(arb(0,eps),arb(0,eps))
    out=[]
    for j in range(n):
        out.append(z)
        if j+1<n:
            z=K*z.exp()
            K=-K
    return out

def scaled(L,a,b):
    # a and b are lifted exponents. Common complex scaling cancels from H i H*/S.
    if b.real>a.real:
        a,b,swap=b,a,True
    else:
        swap=False
    require(b.real-a.real<2,'rescale')
    tiny=acb(arb(0,'1e-300'),arb(0,'1e-300'))
    ratio=tiny if a.real-b.real>900 else (b-a).exp()
    x,y=(ratio,acb(1)) if swap else (acb(1),ratio)
    vec,u=paint(L,x,y)
    inv=tiny if a.real>700 else (-2*a).exp()
    return vec,inv/(u*u)

def smallest(vals):
    return min((abs(a-b).lower(),i,j) for (i,a),(j,b) in itertools.combinations(enumerate(vals),2))

def f(a):
    require(a.is_finite() and abs(a)<arb('1e300'),'display range')
    return float(a.mid())

def logabs(a):
    return abs(a).log()/arb(10).log()

def paint32(bits=1152):
    row,=(r for r in records() if r[:2]==(115,379))
    require(row[2:5]==(128,64,128) and verify(row)>0,'atlas sample')
    with ctx.workprec(bits):
        L=acb(float(xs[115]),float(ys[379]))
        from interval_replay import arc
        require(arc(-L,64,bits) and arc(L,128,bits),'two uniform returns')
        A=ray(-L,64,bits)
        B=ray(L,128,bits)
        T=[]
        for t in range(32):
            vec,spec=[],[]
            for n in range(128):
                a,b=A[n%64],B[(n+2*t)%128]
                d,z=scaled(L,b,a) if n%2 else scaled(L,a,b)
                vec.append(d)
                spec.append(z)
            if t==0:
                require(abs(sum(spec[:127]))<arb(10)**6 and logabs(spec[127])>305017962,
                        'isolated near-zero alignment')
            h=word(vec)
            rev=word(vec[::-1])
            require(h.overlaps(word(vec[37:]+vec[:37])),'cyclic check')
            mean=[sum(x)/128 for x in zip(*vec)]
            T.append(dict(t=t,h=h,rev=rev,mean=mean,spec=sum(spec)/128,vec=vec))
        for key,values in [('forward',[r['h'] for r in T]),('reverse',[r['rev'] for r in T]),
                           ('x',[r['mean'][0] for r in T]),('y',[r['mean'][1] for r in T]),
                           ('z',[r['mean'][2] for r in T]),('inverse square',[r['spec'] for r in T])]:
            gap,i,j=smallest(values)
            print(key,gap.str(9),i,j)
            require(gap>0,key+' pair separation')
        require(all(abs(r['h']-r['rev'])>0 for r in T),'reversal')
        gap64,_,_=smallest([r['h'] for r in T]+[r['rev'] for r in T])
        print('minimum gap across 64 directed traces',gap64.str(10))
        require(gap64>arb('0.0000811'),'trace bound')
        require(sum(a.real for a in A)+64*abs(L).log() < -1 and
                sum(b.real for b in B)+128*abs(L).log() < -1,'scalar sinks')
        require(all(abs(r['spec'])<81 for r in T[1:]),'nonaligned response')
        print('minimum reversal gap',min(abs(r['h']-r['rev']).lower() for r in T).str(10))
        print('dominant base-10 log of minus log gain',logabs(A[63].real).str(10))
        print('other log gain',(sum(b.real for b in B)+128*abs(L).log()).str(12))
        for t in [0,1,2,31]:
            r=T[t]
            print(t,r['h'].str(13),r['rev'].str(13),[x.str(6) for x in r['mean']],logabs(r['spec']).str(13))
        return T

if __name__ == '__main__':
    paint32()
