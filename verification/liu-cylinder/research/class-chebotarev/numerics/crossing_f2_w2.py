"""Exact F2 four-cycle rank of the crossing X(x1,x2,x3,x4) = [x1=x3][x2=x4] at w = 2 (labels Fin 4).
A term (OpenAI Crossing.Term, u+v <= w) contributes sum_{i,j<2^u, a,b<2^v} t1(x1,i,b) t2(x2,i,a) t3(x3,j,a) t4(x4,j,b).
Terms with u+v < 2 embed in u+v = 2 by zero padding, so each term has type (2,0), (1,1) or (0,2).
Decide with z3 whether r terms suffice, for every multiset of types.  F2 shadow only: weaker than NoCrossing."""
import z3, itertools, json, time, sys
N=4
X={(a,b,c,d): int(a==c and b==d) for a in range(N) for b in range(N) for c in range(N) for d in range(N)}
def term_vars(k,u,v):
    U,V=2**u,2**v
    mk=lambda name: [[[z3.Bool(f"{name}{k}_{x}_{p}_{q}") for q in range(V)] for p in range(U)] for x in range(N)]
    return U,V,mk('A'),mk('B'),mk('C'),mk('D')
def solve(types, timeout_ms):
    s=z3.Solver(); s.set('timeout',timeout_ms)
    T=[term_vars(k,u,v) for k,(u,v) in enumerate(types)]
    for (x1,x2,x3,x4),val in X.items():
        prods=[]
        for (U,V,A,B,C,D) in T:
            for i in range(U):
                for j in range(U):
                    for a in range(V):
                        for b in range(V):
                            prods.append(z3.And(A[x1][i][b],B[x2][i][a],C[x3][j][a],D[x4][j][b]))
        acc=prods[0]
        for p in prods[1:]: acc=z3.Xor(acc,p)
        s.add(acc==bool(val))
    t=time.time(); r=s.check(); return str(r), round(time.time()-t,1)
out={}
types_all=[(2,0),(1,1),(0,2)]
for r in (1,2,3):
    for combo in itertools.combinations_with_replacement(types_all,r):
        res,sec=solve(list(combo),int(sys.argv[1]) if len(sys.argv)>1 else 600000)
        out[str(combo)]=dict(result=res,seconds=sec); print(r,combo,res,sec,flush=True)
        if res=='sat': break
    if any(v['result']=='sat' for k,v in out.items() if k.count('(')-1==r): break
json.dump(out,open('crossing_f2_w2.json','w'),indent=1)
