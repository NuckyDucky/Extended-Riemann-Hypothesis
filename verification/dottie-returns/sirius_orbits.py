"""Disk tests for the printed Sirius parameter and a complex neighborhood of it."""
from flint import acb, arb, ctx
from orbit_paint import require, paint, word, f

def sirius():
    return acb('-0.005678126889597915','0.5468711144034041')

def iterate(L,z,n):
    D=acb(1)
    for _ in range(n):
        w=(-L*z).exp()
        z=(L*w).exp()
        D*=-L*L*w*z
    return z,D

def center(L,n,z):
    # Only used to choose a candidate center, never for the test itself.
    for _ in range(14):
        y,D=iterate(L,z,n)
        z=(z-(y-z)/(D-1)).mid()
    return z

def follow(L,c,r,n,delta):
    # Propagate a complex disk and bound the relative derivative error
    # for an independent complex parameter disk of radius delta.
    E=arb(0)
    D=acb(1)
    K=-L
    path=[]
    for j in range(2*n):
        path.append((c,r))
        require(r<1,'disk too wide')
        e=(abs(L)*r+delta*(abs(c)+r)).upper()
        c=(K*c).exp()
        r=(abs(c)*e.expm1()).upper()
        E+=e
        D*=K*c
        K=-K
    err=(abs(D)*((1+delta/abs(L))**(2*n)*E.exp()-1)).upper()
    return c,r,D,err,path

def test(L,c,n,r,delta,source=False):
    y,rad,D,err,path=follow(L,c,r,n,delta)
    for i in range(1,n):
        if n%i==0:
            z,R=path[2*i]
            require(abs(z-c)>R+r,'divisor exclusion')
    if source:
        # T(x)=x-(g^n(x)-x)/(D-1). T contracts and maps the disk into itself.
        _,e0,_,_,_=follow(L,c,arb(0),n,delta)
        require(abs(D)-err>1,'expansion')
        require(abs(y-c)+e0 < (abs(D-1)-err)*r,'Newton inclusion')
    else:
        require(abs(y-c)+rad<r,'return inclusion')
        require(abs(D)+err<1,'contraction')
    return D,err,path

def setup():
    L=sirius()
    p=center(L,95,acb('1.357634915687873','1.1075837956775025'))
    visits=[iterate(L,p,19*j)[0] for j in range(5)]
    z=center(L,19,sum(visits)/5)
    m=center(-L,1,acb('1.946','-0.824'))
    return L,p,z,m

def check_zone(L,p,z,m,delta,radius):
    data=[]
    for K,c,n in [(L,p,95),(L,z,19),(-L,m,1)]:
        D,err,_=test(K,c,n,radius,delta,n==19)
        data.append((abs(D)-err,abs(D)+err))
    return data

def capture(K,x,n,delta,radius):
    # Recenter after each exponential so rounding is charged just once.
    c=acb(1)
    r=arb(0)
    for _ in range(2*n):
        e=(abs(K)*r+delta*(abs(c)+r)).upper()
        require(e<1,'capture enclosure')
        w=(-K*c).exp()
        r=(abs(w)*e.expm1()+w.rad()).upper()
        c=w.mid()
        K=-K
    require(abs(c-x)+r<radius,'capture missed')
    return abs(c-x)+r

def box(point):
    c,r=point
    return c+acb(arb(0,r),arb(0,r))

def portrait(K,path,period):
    # Original Sirius convention, P and its intermediate Q.
    signal=[]
    P=[]
    gains=[]
    for j in range(period):
        p,w=map(box,path[2*j:2*j+2])
        p1=box(path[(2*j+2)%(2*period)])
        axis,u=paint(K,p,w)
        signal.append(axis)
        P.append(p)
        gains.append(-K*K*w*p1)
    return P,signal,gains

def product(L):
    z=acb(1)
    for t in L: z*=t
    return z

def odd_pair(L,path,n):
    # Starting from (z, B(g^k z)), step 1 increments the scalar index by k+1.
    k=n//2
    require(n==2*k+1,'odd lift')
    vec=[]
    for t in range(n):
        i=((k+1)*t)%n
        a=box(path[2*i])
        b=box(path[2*((i+k)%n)+1])
        vec.append(paint(L,a,b)[0])
    return vec

def sirius_check(bits=640):
    with ctx.workprec(bits):
        L,p,z,m=setup()
        delta=arb('1e-10')
        radius=arb('1e-6')
        bounds=check_zone(L,p,z,m,delta,radius)
        require(bounds[0][1] < arb('0.0000021') and bounds[1][0] > arb('2.4')
                and bounds[2][1] < arb('.982'),'neighborhood bounds')
        print('Sirius complex parameter disk radius 1e-10, bounds on |multiplier|',
              [(f(lo),f(hi)) for lo,hi in bounds])
        print('cap to sink and fixed center',
              f(capture(L,p,145,delta,radius)),f(capture(-L,m,1500,delta,radius)))
        small=arb('1e-85')
        portraits=[]
        for K,c,n in [(L,p,95),(L,z,19),(-L,m,1)]:
            D,err,path=test(K,c,n,small,arb(0),n==19)
            P,V,G=portrait(K,path,n)
            require(abs(product(G)-D)<arb('1e-60'),'derivative check')
            require(err<arb('1e-60'),'precision')
            print('scalar',n,'center',c.str(17),'gain',abs(D).str(14))
            portraits.append((P,V,G,path))
        P,V,G,path=portraits[0]
        Z,U,R,source=portraits[1]
        M=portraits[2][0][0]
        fixed=abs(portraits[2][2][0])
        # At every one of the 95 visits recover the integer log sheet.
        for j in range(95):
            e=L*box(path[2*j+1])
            sheet=(e.imag-P[(j+1)%95].arg())/(2*arb.pi())
            require(abs(sheet-int(j%19==14))<arb('1e-60'),'sheet reading')
        visits=[]
        for j in range(0,95,19):
            multiplier=abs(product(G[j:j+19]))
            distances=[abs(P[j+t]-Z[t]) for t in range(19)]
            visits.append((distances[0],multiplier,word(V[j:j+19])))
            require(distances[0]<arb('0.0031'),'first-phase offset')
            print('visit',j,*(item.str(11) for item in visits[-1]))
        require(all(abs(a[2]-b[2])>0 for j,a in enumerate(visits) for b in visits[:j]),
                'paint distinguishes the five marked blocks')
        # The historical cap uses the fixed minus channel, not B(P_j).
        cap=[]
        for point in P:
            cap.extend([paint(L,point,M)[0],paint(L,(L*M).exp(),(-L*point).exp())[0]])
        fullsource=odd_pair(L,source,19)
        print('trace of paired sink and paired source',word(cap).str(11),word(fullsource).str(11))
        print('coordinate gains on paired sink',abs(product(G)).str(12),(fixed**95).str(12))
        return dict(sink=V,source=U,gain=[abs(g) for g in G],repel=[abs(g) for g in R],
                    visits=visits,P=P,Z=Z,cap=cap,pairedSource=fullsource)

if __name__=='__main__':
    sirius_check()
