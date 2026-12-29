"""Run python -B ReducedReview29.py alongside ReducedSlice29.py."""
from ReducedSlice29 import raw_tables as original
from CompactSlice29 import rank
from itertools import combinations, product
B=[((13,13),(6,7)),((8,10),(14,14)),((5,13),(4,13)),((9,12),(1,11)),
   ((1,5),(3,14)),((4,15),(3,2)),((11,15),(12,5)),((7,7),(3,9))]
M=[((7,10),(13,10),(8,10),(15,13)),((13,15),(7,4),(5,15),(15,13)),
   ((3,7),(13,7),(3,15),(15,11)),((2,15),(11,2),(10,15),(1,7)),
   ((9,13),(7,13),(10,11),(2,15)),((6,14),(10,14),(2,6),(12,10)),
   ((4,5),(15,13),(5,7),(12,5)),((9,9),(5,13),(3,13),(5,3)),
   ((9,12),(9,10),(7,10),(12,6)),((1,15),(15,3),(9,13),(10,11)),
   ((9,10),(15,7),(3,9),(11,7)),((12,15),(13,6),(9,13),(5,9)),
   ((14,14),(6,12),(7,13),(3,10)),((3,11),(13,9),(7,15),(2,7)),
   ((3,6),(6,3),(5,15),(6,7))]
J=((15,0),(15,0))
def raw_tables():
    t=original()
    return t[:15]+[J+b for b in B]+M+t[-1:]
D=range(16)
L=[1,-1,-1,-2,1,0,0,0,1,0,0,0,1,0,0,0]
V=[(-1)**(c//2+d.bit_count()) if c%2==0 else 0 for c,d in product(range(4),repeat=2)]
def bit(x,a):return (x>>a)&1
def vec(f,g):
    return tuple(sum(bit(x,a)*bit(y,b) for x,y in zip(f,g)) for a,b in product(range(4),repeat=2))
def dot(x,y):return sum(a*b for a,b in zip(x,y))
def bottom(rows):
    def walk(base,i):
        if len(base)==6:return 1
        total=0
        for j in range(i,17-6+len(base)):
            r=rows[j]
            for k,b in base:
                if r[k]: r=tuple((x-r[k]*y)%1009 for x,y in zip(r,b))
            k=next(h for h,x in enumerate(r) if x)
            q=pow(r[k],-1,1009)
            total+=walk(base+[(k,tuple(x*q%1009 for x in r))],j+1)
        return total
    assert walk([],0)==8008

def mixed(x,y):
    # All pair restrictions separate any triple affinely on the other side.
    for u,v in [(x,y),(y,x)]:
        for i,j in combinations(D,2):
            code=list(zip(*(b for a,b in zip(u,v) if a[i]!=a[j])))
            assert len(set(code))==16
            for a,c in combinations(code,2):
                if all((p+q)%2==0 for p,q in zip(a,c)):
                    assert tuple((p+q)//2 for p,q in zip(a,c)) not in code
    # Packed base-16 sum of three products, each at most 4, so no carries.
    r=[[sum((a[i]*b[j])<<(4*k) for k,(a,b) in enumerate(zip(x,y))) for j in D] for i in D]
    for a,b,c in combinations(r,3):
        for i,j,k in combinations(D,3):
            vals={a[i]+b[j]+c[k],a[j]+b[k]+c[i],a[k]+b[i]+c[j],
                  a[i]+b[k]+c[j],a[k]+b[j]+c[i],a[j]+b[i]+c[k]}
            assert len(vals)==6,(i,j,k)
def check(t,z):
    assert all(0<=a<16 for f in t for g in f for a in g)
    p=[vec(*r[:2]) for r in t]
    q=[vec(*r[2:]) for r in t]
    assert all(v==(1,)*16 for v in q[:15]+p[15:z])
    assert rank(p[:15])==rank(p[:-1])==15 and rank(p)==16
    assert [dot(L,a) for a in p]==[0]*(len(t)-1)+[1] and sum(L)==0
    proj=[a[:4]+a[::4] for a in p]
    assert rank(proj[:-1])==6 and rank(proj)==7
    assert all(any(bit(h,1) for h in r[2]) for r in t[:15]+t[-1:])
    assert all(not bit(h,0) for g in t[-1][2:] for h in g)
    pts=list(product(range(4),repeat=4))
    rows=[]
    for (f,g,h,k),u,v in zip(t,p,q):
        row=[sum(bit(k[i],d)*bit(f[j],a)*bit(g[j],b)*bit(h[i],c)
                for i,j in product(range(2),repeat=2)) for a,b,c,d in pts]
        assert row==[x*y for x in u for y in v]
        assert dot(row[::16],L)==dot(row[:16],V)==0
        rows.append(row)
    assert L[0]==V[0]==1 and sum(map(bool,L))==7 and sum(map(abs,V))==8
    assert rank(rows)==len(t)
    for axis in range(4):
        for f in product(range(4),repeat=3):
            idx=[pts.index(f[:axis]+(i,)+f[axis:]) for i in range(4)]
            assert rank([[r[i] for i in idx] for r in rows])==4
    bottom(list(zip(q[0],*q[15:z])))
    mixed(p[z:-1],q[z:-1])
    print("PASS",len(t),"terms, 256 slices, margins, mixed tests and witnesses")
if __name__=="__main__":
    if not __debug__:raise SystemExit("Assertions required")
    check(original(),25)
    check(raw_tables(),23)
