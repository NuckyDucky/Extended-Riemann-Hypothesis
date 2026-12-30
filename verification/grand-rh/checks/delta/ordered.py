"""Two routes through the moving family. Integer determinant from exact slot
components for every p, and a separate Hamilton-product implementation for controls."""
from coefficients import ROOT
import csv,math,json,cmath
from paired import reciprocal,norm

def det3(x,y,z):
    a,b,c=x
    d,e,f=y
    g,h,i=z
    return a*(e*i-f*h)+b*(f*g-d*i)+c*(d*h-e*g)

def two_labels(t,d,K=3,den=4,top=5):
    # z=(t+i sqrt(D))/2, c=(1−i sqrt(K))/(den/2).
    # Write (den*c*z)^m using (1−i sqrt(K))^m = a+i b sqrt(K),
    # (t+i sqrt(D))^m=u+i v sqrt(D). The imaginary coordinates of the
    # packed word are (A+B,C,A−B) / den^m, where A=b u sqrt(K),
    # B=a v sqrt(D), C=a u+b v sqrt(KD). Re(abc−cba)=−2 det.
    # Swapping labels negates v in all three rows. Store both the sum
    # and the coefficient of sqrt(KD) in the difference.
    D=4*d-t*t
    a,b,u,v=1,0,1,0
    rows=[]
    for _ in range(top+1):
        rows.append((b*u,a*v,b*v,a*u))
        a,b=a+K*b,b-a
        u,v=t*u-D*v,u+t*v
    both,odd=[],[]
    for m in range(top+1):
        r=[rows[j] for j in (1,2,m)]
        num=-8*K*D*det3(*(x[:3] for x in r))
        o=-8*det3(*((x[0],x[1],x[3]) for x in r))
        assert num%den**(m+3)==0
        both.append(num//den**(m+3))
        odd.append(o/den**(m+3))
    return both,odd

def mul(q,r):
    a,b,c,d=q
    w,x,y,z=r
    return a*w-b*x-c*y-d*z,a*x+b*w+c*z-d*y,a*y-b*z+c*w+d*x,a*z+b*y-c*x+d*w
def skew(a,b,c): return mul(mul(a,b),c)[0]-mul(mul(c,b),a)[0]
def R(q): return q[0],q[3],q[1],q[2]
def C(q): return q[0],-q[2],-q[1],-q[3]
def pack(z,c,m,side):
    a=z**m
    b=c**m
    pair=(a.real,a.imag,a.real,-a.imag)
    clock=(b.real,b.imag,0,0)
    if side=='flat': return pair
    if side=='left': return mul(clock,pair)
    return mul(pair,clock)
def test_frame(t,d):
    z=complex(t,math.sqrt(4*d-t*t))/(2*math.sqrt(d))
    c=cmath.exp(-1j*math.pi/3)
    errors=[]
    r=[]
    for w in [z,z.conjugate()]:
        for k in [3,4]:
            for side in ['left','flat','right']:
                abc=[pack(w,c,m,side) for m in (1,2,k)]
                s=skew(*abc)
                errors.extend(abs(s-skew(*map(op,abc))) for op in [R,C])
                if side!='left': errors.append(abs(s))
                else: r.append(s)
    sk,odd=two_labels(t,d,top=4)
    for i,k in enumerate([3,4]):
        errors.append(abs(r[i]+r[i+2]-sk[k]/d**((k+3)/2)))
        errors.append(abs(r[i]-r[i+2]-odd[k]*math.sqrt(3*(4*d-t*t))/d**((k+3)/2)))
    return max(errors),r

def run():
    worst=0
    hist={}
    examples=[]
    n=0
    count=0
    samples={}
    with (ROOT/'words.csv').open('w',newline='') as fp:
        writer=csv.writer(fp)
        writer.writerow(['p','B3','B4','recoveredTau','quarterPhaseMod23'])
        for line in (ROOT/'primes.csv').read_text().splitlines()[1:]:
            p,t,old,_=map(int,line.split(','))
            d=p**11
            B,_=two_labels(t,d)
            assert B[:3]==[0,0,0]
            assert 2*B[3]==3*d*(t*t-4*d)*(t*t-d)
            assert B[3]!=0
            recovered,r=divmod(B[4],B[3])
            assert r==0 and recovered==t
            assert B[5]==d*B[3]
            raw=two_labels(t,d,K=1,den=2,top=3)[0][3]
            assert raw==8*d*(t*t-2*d)*(t*t-4*d)
            writer.writerow([p,B[3],B[4],recovered,raw%23])
            if p!=23:
                assert raw%23=={-1:1,0:5,2:0}[old]
                hist[raw%23]=hist.get(raw%23,0)+1
            if p<=10000 or p==67531:
                err,words=test_frame(t,d)
                count+=1
                worst=max(worst,err)
                if p in (2,3,5,7,13,23,59,67531):
                    examples.append(dict(p=p,tau=t,skews=words,ratio=recovered,quarterMod=raw%23))
                if p in (2,3,5): samples[p]=complex(t,math.sqrt(4*d-t*t))/(2*math.sqrt(d))
            n+=1
    assert worst<1e-12
    # Cross-prime control. Changing one prime's labels independently is allowed.
    c=cmath.exp(-1j*math.pi/3)
    # Use different exponents to avoid accidental coplanarity.
    cross=[]
    for mask in range(8):
        seq=[pack(samples[p].conjugate() if mask>>i&1 else samples[p],c,i+1,'left') for i,p in enumerate((2,3,5))]
        cross.append(skew(*seq))
    assert abs(cross[0]-cross[1])>.001
    extra=[]
    for p in [3,67531]:
        u,v=reciprocal(p,p**5)
        b=norm(u,v)
        assert b%p**3==0 and b%p**4!=0
        # Independent direct integral linear recurrence.
        x,y,z=3,-1,1
        for i in range(p): x,y,z=y,z,x-z
        assert (y-u)%p**5==0 and (x+1-v)%p**5==0
        assert norm(y,x+1)%p**4==b%p**4
        extra.append([p,3,(b//p**3)%p])
    out={'exact':n,'quarterPhaseResidues':hist,'HamiltonChecks':count,'worstAbs':worst,
         'examples':examples,'mixed':cross,'billHigher':extra}
    (ROOT/'ordered.json').write_text(json.dumps(out,indent=2))
    print(out)
if __name__=='__main__':
    if not __debug__: raise RuntimeError('Assertions required')
    run()

