"""Check Liu pp. 129–138 with exact rationals. Run next to the Lean modules
or pass the directory containing LiuAllocation.lean and LiuThirty.lean.

Table entries, zero enclosures and prime-side centers are inputs from the paper.
We do not reconstruct any prime sieve, argument-principle count or actual zeros.
The prefix tests check necessary conditions, not existence of actual zeros.
"""
from fractions import Fraction as F
from itertools import product
from math import ceil, factorial, floor, isqrt
from pathlib import Path
import ast
import re
import sys

if not __debug__:
    raise SystemExit("Run without -O. This checker uses assertions.")

U = 10**9
S = 10**21
# pp. 129, 135. Ordinate centers and half-widths in units 10^-9.
coarse = [
    ("N",461445662,5000), ("V",496811861,5000), ("N",508778826,5000),
    ("W",557936563,5000), ("W",872044615,50000), ("N",904745971,50000),
    ("N",987613031,50000), ("W",1006432330,50000), ("V",1010008370,50000),
    ("W",1211724730,1000000), ("N",1261663090,1000000), ("V",1303697810,1000000),
    ("W",1309771610,1000000), ("N",1376188970,1000000), ("W",1446559900,1000000),
]
fine = [
    ("W",239506191,10), ("W",373387861,12), ("N",461442507,25),
    ("V",496811644,1), ("N",508782538,25), ("W",557936828,12),
    ("W",872044797,50), ("N",904737732,200), ("N",987624934,400),
    ("W",1006431979,100), ("V",1010009192,1), ("W",1211725273,500),
    ("N",1261626058,2000), ("V",1303697682,1), ("W",1309770755,600),
    ("N",1376258711,5000), ("W",1446560830,500), ("N",1644444219,80000),
    ("V",1709531218,1), ("N",1729780828,200000), ("W",1871244145,25000),
    ("N",1882468620,1200000), ("N",1906882898,1200000), ("W",1918404157,50000),
    ("W",2006196697,50000), ("W",2153989810,50000), ("N",2256121984,1200000),
    ("W",2259742903,50000), ("N",2348302084,2500000), ("V",2465692341,1),
]
# p. 131, order t = 23/4, 53/8. These are supplied approximations.
Q = [
    (293945892079,243978504048), (241901019923,194914180527),
    (225728712195,179978065053), (166970864157,127158936659),
    (12617690892,6486322856), (9034087878,4413907500),
    (3666813980,1561842318), (2955138674,1218051922), (2835116588,1161231136),
]
# pp. 132, 135, 138. (width parameter t, modulation w, center, allowance)
first_tests = [(F(23,4),0,-73682759121,1045500000), (F(53,8),0,-66885155279,724000000)]
two_tests = [(F(7,2),0,-96993421,181), (F(9,2),0,-84924891,65)]
five_tests = [
    (F(4),0,-90440702316,14943), (F(9,2),0,-84924890530,15432),
    (F(3),F(9,2),-13421016861,1975229), (F(3),0,-105026714102,410542),
    (F(13,4),F(9,4),-66881684175,175886),
]
prefix20 = (0,0,-1,0,1,0,0,-1,1,0,0,0,-1,0,0,1,0,1,0,-1)
prefix25 = prefix20+(0,-1,1,0,0)
old = [(-1,0,1,0,0,-1,1,b,-b) for b in (-2,0,2)]


def et(kind):
    assert kind in ("W","N","V")
    return 1 if kind=="N" else 2


def verify_intervals():
    for table in (coarse,fine):
        assert all(0<r<a for _,a,r in table)
        assert all(a+r < b-s for (_,a,r),(_,b,s) in zip(table,table[1:]))
    assert len(coarse)==15 and len(fine)==30
    for (k,a,r),(l,b,s) in zip(coarse,fine[2:]):
        assert k==l and abs(a-b)+s<r
    for (k,a,r),l,u in zip(fine,(239000000,240000000),(240000000,375000000)):
        assert k=="W" and l<a-r<a+r<u
    # pp. 134 and 142, the refined brackets for V lie inside the previous ones.
    brackets = [(4968116443,49681164445),(10100091914,101000919151),
                (13036976821,130369768220),(17095312181,170953121825),
                (24656923413,246569234145)]
    v = [(a,r) for k,a,r in fine if k=="V"]
    assert len(v)==len(brackets)
    for (a,r),(b,c) in zip(v,brackets):
        assert 100*(a-r)<10*b<=c<c+3<10*(b+3)<100*(a+r)
    assert [(k,sum(l==k for l,a,r in fine if a+r<1600000000),
             sum(l==k for l,a,r in fine if a+r<2500000000))
             for k in ("W","N","V")]==[("W",8,13),("N",6,12),("V",3,5)]
    print("All 15 intervals (48) contain their (53) refinements with index shift +2.")
    print("Slots 8,9 -> 10,11. First 2 W and all 5 V endpoint refinements checked.")


def exp_bounds(x, *, scale=S, depth=6, degree=25):
    """Odd and even Taylor bounds at x/2^depth, evaluated by rational Horner."""
    z=F(x,2**depth)
    assert 0<=z<=1 and degree%2==1
    def poly(n):
        y=F(1)
        for j in range(n,0,-1):
            y=1-z*y/j
        return y
    lo=floor(scale*poly(degree))
    hi=ceil(scale*poly(degree+1))
    for _ in range(depth):
        assert 0<lo<=hi
        lo,hi=lo**2//scale,(hi**2+scale-1)//scale
    return F(lo,scale), F(hi,scale)


def tighter(x):
    return exp_bounds(x,scale=10**45,depth=7,degree=39)


def check_tails():
    """Scalar checks using (50), (51) and the p. 135 analogues as hypotheses."""
    pi_lo=F(3141592653589793238,10**18)
    # A lower pi bound is all the upper estimates use. Check via Machin.
    def atan(q,n):
        return sum(F((-1)**i,(2*i+1)*q**(2*i+1)) for i in range(n))
    assert pi_lo < 16*atan(5,16)-4*atan(239,15)
    for tests,scale,cutoff,remote_x,constant,errors in (
        (first_tests,10**12,22,F(231,100),90,
         [(2694795,27337363,153364928,65092521,796805289),
          (2519523,447264950,20319281,50101193,203300805)]),
        (two_tests,10**9,24,6,150,
         [(F("66.2"),F("0.001"),F("113.74")),(F("62.6"),F("1.255"),F("0.282"))])):
        for col,((t,_,_,allowance),err) in enumerate(zip(tests,errors)):
            assert sum(err)<=allowance
            troot=F(5,4*pi_lo*t)
            root_hi=F(isqrt(floor(troot*10**60))+1,10**30)
            term=F(7,5)*root_hi*(1+1/(cutoff/(2*t)-F(1,2)))
            assert scale*term*tighter(cutoff**2/(4*t)-F(cutoff,2))[1]<=err[1]
            assert scale*constant*tighter(remote_x*t)[1]<=err[2]
            if tests==first_tests:
                ordinate=last=0
                for i,(k,a,r) in enumerate(coarse):
                    lo=tighter(t*F(a+r,U)**2)[0]
                    hi=tighter(t*F(a-r,U)**2)[1]
                    if i<9:
                        ordinate+=et(k)*max(Q[i][col]-lo*scale,hi*scale-Q[i][col])
                    else:
                        last+=et(k)*hi*scale
                assert ordinate<=err[3] and last<=err[4]
                print(f"p. 132 t={t}, ordinate and last-six ceilings",ceil(ordinate),ceil(last))
    print("p. 132 and 135 error sums and scalar tails pass, conditional on displayed estimates.")


def pair(t,w,a,r):
    """p. 136. Independent narrower enclosures check every radius."""
    y,h=F(a,U),F(r,U)
    m=exp_bounds(t*y*y)[0]
    low=exp_bounds(t*(y+h)**2)[0]
    high=exp_bounds(t*(y-h)**2)[1]
    radius=max(m-low,high-m)
    assert w==0 and low<=m<=high
    for v in (y+h,y,y-h):
        lower,upper=tighter(t*v*v)
        assert m-radius<=lower<=upper<=m+radius
    assert m<=tighter(t*y*y)[0]
    assert (S*m).denominator==(S*radius).denominator==1
    return int(S*m),int(S*radius)


def modulated(t,w,a,r):
    """p. 138. Includes the unmodulated widths of that five-column test."""
    y,h=F(a,U),F(r,U)
    x=w*y
    epsilon=F(1,10**50)
    assert 0<=x<=F(45,4) and F(45,4)**102/factorial(102)<epsilon
    lower,upper=exp_bounds(t*y*y)
    sin=sum((-1)**j*x**(2*j+1)/factorial(2*j+1) for j in range(51))
    cos=sum((-1)**j*x**(2*j)/factorial(2*j) for j in range(51))
    d1=upper*(abs(w*sin+2*t*y*cos)+epsilon*(w+2*t*y))
    d2=exp_bounds(t*(y-h)**2)[1]*((w+2*t*(y+h))**2+2*t)
    return floor(S*lower*cos),1+ceil(S*(upper-lower+epsilon+h*d1+h*h*d2/2))


def columns(tests,table,weights,multiplier):
    return [(z*multiplier,err*multiplier,[weights(t,w,a,r) for _,a,r in table])
            for t,w,z,err in tests]


def admissible(col,digits,limits):
    """The entire interval is recomputed from the prefix, no incremental state."""
    z,err,values=col
    n=len(digits)
    bound=err+sum(e*(abs(q)+b) for e,(q,b) in zip(limits[n:],values[n:]))
    lo=sum(d*q-abs(d)*b for d,(q,b) in zip(digits,values))-bound
    hi=sum(d*q+abs(d)*b for d,(q,b) in zip(digits,values))+bound
    return lo<=z<=hi


def prefixes(cols,table,n):
    limits=[et(k) for k,_,_ in table]
    results=[[()]]
    for e in limits[:n]:
        results.append([v+(j,) for v in results[-1] for j in range(-e,e+1,2)
                        if all(admissible(c,v+(j,),limits) for c in cols)])
    return results[1:]


def compare_lean(base,cols):
    def lean_rows(name):
        data=(base/(name+".lean")).read_text(encoding="utf8")
        lst=re.search(r"def (?:rows|inputs) : List \w+ := \[(.*?)\]",data,re.S).group(1)
        return [tuple(map(int,x.split(","))) for x in re.findall(r"\(([\d,\s]+)\)",lst)]
    assert lean_rows("LiuAllocation")==[(et(k),*q) for (k,_,_),q in zip(coarse,Q)]
    assert lean_rows("LiuThirty")==[(et(k),*cols[0][2][i],*cols[1][2][i])
                                     for i,(k,_,_) in enumerate(fine)]
    print("All 9 and 30 rows agree with the supplied Lean modules.")


def verify_quaternions():
    """Hamilton products from the old marks and turn permutations."""
    marks=[(0,1,-1,0),(0,0,1,1),(0,-1,0,-1)]

    def mult(a,b):
        r,i,j,k=a
        s,u,v,w=b
        return (r*s-i*u-j*v-k*w, r*u+i*s+j*w-k*v,
                r*v+j*s+k*u-i*w, r*w+k*s+i*v-j*u)

    def add(*terms):
        return tuple(map(sum,zip(*terms)))

    def scale(n,q):
        return tuple(n*x for x in q)

    def interaction(shift):
        # The original marks are pure imaginary, so -star(mark)=mark.
        return add(*(mult(marks[(i+shift)%3],m) for i,m in enumerate(marks)))

    t,r=interaction(1),interaction(2)
    fwd=lambda q:mult(mult(t,q),r)
    rev=lambda q:mult(mult(r,q),t)
    assert t==(3,3,3,-3) and r==(3,-3,-3,3)
    assert mult(t,r)==mult(r,t)==(36,0,0,0)
    for n,q in enumerate(marks):
        assert fwd(q)==scale(36,marks[(n+2)%3])
        assert rev(q)==scale(36,marks[(n+1)%3])
    # Equality of the two linear maps below on each basis vector.
    for n in range(4):
        q=tuple(int(i==n) for i in range(4))
        _,i,j,k=q
        assert add(fwd(q),scale(-1,rev(q)))==scale(36,(0,j+k,-i-k,j-i))
    (a,b),(c,d)=Q[-2:]
    det=a*d-b*c
    assert det==-21720169660928472
    for (x,y),scores in zip((p[-2:] for p in old),[(-12,144),(0,0),(12,-144)]):
        plain=add(scale(x,t),scale(y,r))
        marked=add(scale(x,fwd(marks[0])),scale(y,rev(marks[0])))
        assert (plain[1],marked[3])==scores
        assert marked[3]*det==36*((a+c)*(b*x+d*y)-(b+d)*(a*x+c*y))
    print("Quaternion turn table, linear difference, determinant and signed readings pass.")


def signed_column(cols,p,q):
    """Combine centers before taking absolute values, radii separately."""
    (z,e,u),(zz,ee,v)=cols
    assert p>=0 and q>=0
    return (p*z-q*zz,p*e+q*ee,
            [(p*x-q*y,p*a+q*b) for (x,a),(y,b) in zip(u,v)])


def check_signed(cols,history):
    limits=[et(k) for k,_,_ in fine]
    for n,p,q,want in [(15,1,8,399180137449307236),(16,7,57,821252143606654726)]:
        proj=signed_column(cols,p,q)
        tail=sum(e*(abs(x)+r) for e,(x,r) in zip(limits[n:],proj[2][n:]))
        assert tail==want
        kept=[d for d in history[n-1] if admissible(proj,d,limits)]
        if n==15:
            assert len(kept)==5 and {d[9:11] for d in kept}=={(-2,0),(0,0)}
            joined=[d for d in kept if d[:2]==(0,0) and d[2:11] in old]
            assert len(joined)==2 and {d[9:11] for d in joined}=={(0,0)}
        else:
            assert kept==[prefix20[:16]]
        print(f"Signed {p}A-{q}B at n={n}, tail {tail}, surviving prefixes {len(kept)}.")


def check_scans(base):
    a=[(z,b,[(row[i],0) for row in Q]) for i,(_,_,z,b) in enumerate(first_tests)]
    limits=[et(k) for k,_,_ in coarse[:9]]
    vectors=list(product(*(range(-e,e+1,2) for e in limits)))
    singles=[set(d for d in vectors if admissible(c,d,limits)) for c in a]
    assert len(vectors)==3888 and list(map(len,singles))==[9,9]
    assert sorted(singles[0]&singles[1])==old
    first=prefixes(a,coarse[:9],9)
    assert list(map(len,first))==[2,4,5,2,4,4,6,11,3] and first[-1]==old
    print("p. 132 direct Cartesian product 3888, individual 9/9, joint",list(map(len,first)))
    b=columns(two_tests,fine,pair,10**12)
    compare_lean(base,b)
    second=prefixes(b,fine,30)
    assert list(map(len,second[:20]))==[3,7,12,22,30,18,21,22,30,29,14,19,27,38,22,13,1,1,1,1]
    assert second[19]==[prefix20]
    print("p. 136 counts, extended to n=30",list(map(len,second)))
    for n in range(11,18):
        found=second[n-1]
        joint=[p for p in found if p[:2]==(0,0) and p[2:11] in old]
        assert len(joint)==[3,7,10,16,11,8,1][n-11]
        assert {p[9:11] for p in joint}==({(0,0)} if n==17 else {d[7:] for d in old})
        if n==16:
            assert {p[9:11] for p in found}=={(-2,2),(0,0),(2,-2),(-2,0),(0,-2)}
            print("  n=16 slots 10/11",sorted({p[9:11] for p in found}),
                  "earlier-compatible",len(joint), sorted({p[9:11] for p in joint}))
    check_signed(b,second)
    c=columns(five_tests,fine,modulated,10**9)
    # Compare all five columns and starting residuals in the Lean input.
    actual = (base / 'LiuFullCounts.lean').read_text(encoding='utf8')
    table = ast.literal_eval(actual.split('def rows : List Row :=', 1)[1].split('/--', 1)[0].strip())
    start = ast.literal_eval(actual.split('def start : List Cell :=', 1)[1].split('theorem table_shape', 1)[0].strip())
    assert table == [(et(k), [col[2][i] for col in c]) for i, (k, _, _) in enumerate(fine)]
    assert start == [(-z, e) for z, e, _ in c]
    print("All 150 modulated cells and five initial residuals match Lean.")
    third=prefixes(c,fine,30)
    assert list(map(len,third[:25]))==[3,5,9,11,12,5,6,8,13,21,10,11,14,16,8,5,1,1,1,1,3,4,5,2,1]
    assert third[24]==[prefix25]
    print("p. 138 counts, extended to n=30",list(map(len,third)))
    # The last five rows have only 3*2*3*2*3=108 possible suffixes.
    # Check every suffix directly without the intermediate prefix tests.
    limits=[et(k) for k,_,_ in fine]
    def extensions(cols,start):
        suffixes=product(*(range(-e,e+1,2) for e in limits[len(start):]))
        return [start+end for end in suffixes if all(admissible(col,start+end,limits) for col in cols)]
    assert second[-1]==extensions(b,prefix20) and len(second[-1])==600
    assert third[-1]==extensions(c,prefix25) and len(third[-1])==84
    assert set(third[-1])<=set(second[-1])
    for j in (-1,1):
        assert prefix25+(0,j,0,j,0) in third[-1]
    print("Two widths give 600 full integer vectors, five tests give 84, including both Lean witnesses.")


if __name__=="__main__":
    verify_intervals()
    check_tails()
    verify_quaternions()
    check_scans(Path(sys.argv[1]) if len(sys.argv)>1 else Path(__file__).resolve().parent)
