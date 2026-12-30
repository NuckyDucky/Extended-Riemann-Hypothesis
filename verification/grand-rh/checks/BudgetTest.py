"""Exact arithmetic checks for recursive budgets, sign reversal and fixed pieces."""
from fractions import Fraction as F
from itertools import accumulate,combinations,product
from math import isqrt
from decimal import Decimal,localcontext
from pathlib import Path
import hashlib,json
root=Path(__file__).resolve().parent
def show(x,prec=16):
    with localcontext() as c:
        c.prec=prec
        return str(Decimal(x.numerator)/Decimal(x.denominator))
def en(a):
    # y_i = a_i + y_(i-1)/2. Store 2^i times the accumulated price and prefix.
    y=e=0
    for j,x in enumerate(a):
        e=2*e+((x*x)<<j)+2*x*y
        y+=x<<j
    return F(e,1<<(len(a)-1))
def direct(a):
    return sum(F(x*y,1<<abs(i-j)) for i,x in enumerate(a) for j,y in enumerate(a))
def square(a):
    out=[0]*(2*len(a)-1)
    for i,x in enumerate(a):
        out[2*i]+=x*x
        for j in range(i):
            out[i+j]+=2*x*a[j]
    return out
def reversal():
    p=q=[1]
    rows=[]
    for k in range(1,12):
        p,q=p+q,p+[-x for x in q]
        if not k%2:continue
        b=[1,-1]*(len(q)//2)
        for mode in ['balanced','open']:
            a0=([1] if mode=='open' else [])+q
            b0=([1] if mode=='open' else [])+b
            assert sorted(a0)==sorted(b0) and sum(a0)==(mode=='open')
            assert min(accumulate(a0))==min(accumulate(b0))==sum(a0)
            a2,b2=map(square,[a0,b0])
            assert sum(a2)==sum(b2)==sum(a0)**2
            aa,bb,xx,yy=[en(s) for s in (a0,b0,a2,b2)]
            if k<=5: assert all(en(s)==direct(s) for s in (a0,b0,a2,b2))
            if k>1: assert aa>bb
            if k>=5 or (k==3 and mode=='balanced'): assert xx<yy
            if k==3 and mode=='open': assert xx>yy
            if k==11:assert 100*xx<yy
            n=len(q)
            if mode=='balanced':
                assert (k==1 and aa==1) or (k>=3 and n<=aa<=n+4)
                assert bb==F(n,3)+F(4,9)*(1-F(1,2)**n)
                assert xx<=2*n*aa and yy>=F(2*n**3+n,9)
            rows.append(dict(order=k,n=len(a0),mode=mode,peak_A=max(accumulate(a0)),
                peak_B=max(accumulate(b0)),a=show(aa),b=show(bb),asq=show(xx),bsq=show(yy),
                early=show(aa/bb),late=show(xx/yy),
                early_ratio_exact=str(aa/bb),late_ratio_exact=str(xx/yy)))
    return rows
def pieces(m):
    width=(m+1)//2
    peak=max(m,2 if m==1 else 3)
    steps={'S':-2,'T':0,'C':1}
    chars=['T']+['C'*i for i in range(1,width+1)]
    for v in range(1,peak+1):
        s='S'*(v//2)+'CS'*(v%2)
        if len(s)<=width: chars.append(s)
    if width>=2:chars.append('SC')
    def covers(word):
        mask=0
        for x in range(m+1):
            states=list(accumulate((steps[a] for a in word),initial=x))
            if min(states[1:-1])<1 or max(states)>peak:continue
            y=states[-1]
            if y<0 or y>m or x+y==0: continue
            mask|=1<<(x*(m+1)+y)
        return mask
    target=(1<<((m+1)**2))-2
    pairs=[[covers(a+b) for b in chars] for a in chars]
    for n in range(1,len(chars)+1):
        if n*(n+1)//2<2*m+1:continue
        for I in combinations(range(len(chars)),n):
            mask=0
            for i in I:
                for j in I:mask|=pairs[i][j]
            if mask==target:
                chosen=[chars[i] for i in I]
                checks=[]
                for x,y in product(range(m+1),repeat=2):
                    if x==y==0:continue
                    options=[(len(chars[i]+chars[j]),chars[i]+'|'+chars[j])
                        for i in I for j in I if (pairs[i][j]>>(x*(m+1)+y))&1]
                    checks.append((x,y,min(options)[1]))
                return dict(m=m,width=width,peak=peak,pieces=n,library=chosen,ordered=isqrt(2*m)+1,
                    flat=2*m+1,scripts=checks if m==12 else [])
    raise ValueError(m)
def qmul(x,y):
    a,b,c,d=x;w,u,v,t=y
    return a*w-b*u-c*v-d*t,a*u+b*w+c*t-d*v,a*v-b*t+c*w+d*u,a*t+b*v-c*u+d*w
def test_words():
    rows=[]
    for q in [3,5]:
        for r in [2,4]:
            mod=1+r*r
            for m,a,b in product(range(q*q),range(q),range(q)):
                N=(0,2*r*q,-m*mod,q*(1-r*r)-mod)
                W=lambda a:(1,a,r,-r*a)
                assert -qmul(qmul(W(a),W(b)),N)[0]==2*r*mod*(q*a+b-m)
        for mode in ['original','repaired']:
            alphabet=[(1,a,1,0) if mode=='original' else (1,a,2,-2*a) for a in range(q)]
            states={(1,0,0,0)}
            counts=[]
            for k in range(1,7):
                states={qmul(x,y) for x in states for y in alphabet}
                if mode=='repaired':
                    assert len(states)==q**k
                    for a,b,c,d in states:
                        digit=b*pow(a,-1,5)%5
                        assert digit<q and a%5==pow(2,k-1,5) and c%5==a*2%5
                counts.append(len(states))
            if mode=='original':assert counts==([3,9,27,79,218,596] if q==3 else [5,25,125,615,2922,13783])
            rows.append(dict(q=q,mode=mode,counts=counts))
    return rows
def energy_budgets():
    # Use orthogonal real and imaginary components of the retained and live parts.
    v=[F(x,50) for x in [2,2,2,9,9,9,9,8]]
    pair=[F(0)]*64
    for a,b in product(range(8),repeat=2):
        pair[a+8*(7-b)]=v[b]/8
    r=F(1,50)
    assert sum(pair)==1 and sum(x*x for x in pair)==r==pair[0]
    weights=[F(1)]
    results=[]
    for k in range(3):
        assert len(weights)==64**k and sum(weights)==1 and sum(x*x for x in weights)==r**k
        # P(z)=α+(1-α)W(z), α=(1+7i)/50
        real=[F(49,50)*x for x in weights];real[0]+=F(1,50)
        imag=[-F(7,50)*x for x in weights];imag[0]+=F(7,50)
        assert sum(real)==1 and sum(imag)==0
        def whiten(f):
            d=[-2*f[0]]+[a-2*b for a,b in zip(f,f[1:])]+[f[-1]]
            e=y=F()
            for a in d:
                e+=a*(a+y)
                y=a+y/2
            assert y==0 and e==3*sum(x*x for x in f)
            return e
        now=whiten(real)+whiten(imag)
        assert now==3*(r+(1-r)*r**k)
        if k:
            dist=F(0)
            for xs,ys in zip(old,(real,imag)):
                dist+=whiten([b-a for a,b in zip(xs+[F(0)]*(len(ys)-len(xs)),ys)])
            assert prev-now==dist
        prev=now;old=(real,imag)
        results.append(dict(k=k,kept=str(now),billed=str(3-now),raw=str(3*r**k)))
        if k<2:weights=[y*x for y in pair for x in weights]
    return results
def main():
    data=dict(script=hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
              reversals=reversal(),alphabet=[pieces(m) for m in range(1,13)],
              products=test_words(),budget=energy_budgets())
    assert [x['pieces'] for x in data['alphabet']]==[3,3,5,5,5,5,6,6,7,7,8,8]
    assert len(data['alphabet'][-1]['scripts'])==168
    dest = root/'BudgetTest.json'
    if args.write:
        dest.write_text(json.dumps(data,indent=2)+'\n',encoding='utf8',newline='\n')
    else:
        assert dest.read_text(encoding='utf8') == json.dumps(data,indent=2)+'\n', 'BudgetTest.json differs'
        print('Verified', dest.name)
    for d in data['reversals'][-2:]:print(d['n'],d['early'],d['late'])
    print(data['alphabet'][-1]['library'],data['budget'])
if __name__=='__main__':
    import argparse
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--write',action='store_true',help='replace the saved receipt')
    args=parser.parse_args()
    main()
