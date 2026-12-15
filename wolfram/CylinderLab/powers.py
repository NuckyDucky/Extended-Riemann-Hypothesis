"""Check the primitive eta rule at all unramified p^r (p>=5) through 2^25.
The eta branch sees only n, never the prime classifier. Lift by Newton/Hensel independently.
"""
from math import isqrt,gcd
from collections import Counter
import json
from fit import inputs
def eta(n):
    for Y in range(1,isqrt(24*n//23)+1,2):
        if not Y%3:continue
        x2=24*n-23*Y*Y
        X=isqrt(x2)
        if X*X!=x2 or gcd(X,Y)!=1:continue
        x=X if X%6==5 else -X
        y=Y if Y%6==5 else -Y
        assert gcd(y,n)==1
        yield (1 if (x-y)%4==0 else -1,(-x*pow(y,-1,n))%n)
def delta(p):
    # Transparent reference version of the widget power-sum recurrence.
    s=[3,0,2]
    for j in range(3,2*p+2):s.append((s[-2]+s[-3])%p)
    return (s[2*p+1]-s[p+2])%p
def check():
    p,c=inputs()
    counts=Counter()
    examples=[]
    for v,id in zip(p,c):
        v=int(v)
        if v*v>=2**25:break
        if v in (2,3,23):continue
        d=delta(v) if id in (2,3) else None
        n,r=v,1
        while n*v<2**25:
            n*=v
            r+=1
            a=sorted(eta(n))
            if d is not None:
                d=(d-(d*d+23)*pow(2*d,-1,n))%n
                assert (d*d+23)%n==0
            if id==0:
                assert a==[]
                counts['inert']+=1
            elif id==1 or r%3==0:
                assert len(a)==2 and a[0][0]==a[1][0]==1 and a[0][1]+a[1][1]==n
                counts['paired']+=1
            else:
                assert a==[(-1,d if r%3==1 else n-d)],(n,d,a)
                counts['same' if r%3==1 else 'inverse']+=1
            if v==13:examples.append([v,r,n,d,a])
    result=dict(counts=dict(counts),total=sum(counts.values()),orbit_13=examples)
    print(result)
    open('powers.json','w').write(json.dumps(result,indent=2))
if __name__=='__main__':check()
