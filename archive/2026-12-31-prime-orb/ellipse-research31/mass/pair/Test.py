import math,json
def get(n,a):
    bound=math.isqrt(4*a*n//23)
    result=[]
    for y in range(-bound,bound+1):
        d=4*a*n-23*y*y
        z=math.isqrt(d)
        if z*z!=d: continue
        for w in sorted({-z,z}):
            if (w-y)%(2*a)==0:
                x=(w-y)//(2*a)
                assert a*x*x+x*y+(6//a)*y*y==n
                result.append((x,y))
    return result
out={}
for n,a,b in [(2**11-1,0,0),(2**23-1,4,2),(47,0,2),(178481,0,2),(89,0,0),(23,2,0)]:
    A,B=get(n,1),get(n,2)
    assert (len(A),len(B))==(a,b)
    out[n]=dict(A=A,B=B)
print(json.dumps(out))
