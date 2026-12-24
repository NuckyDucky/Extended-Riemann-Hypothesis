"""Last open F2 case at w = 2, r = 3: one (2,0) term A(x1,x2)B(x3,x4), one (0,2) term C(x2,x3)D(x4,x1),
one (1,1) term.  X = [x1=x3][x2=x4] is invariant under (g on leg 1, g^{-T} on leg 3) and (h on leg 2,
h^{-T} on leg 4) for g,h in GL4(F2); these preserve every term type.  So A can be put in normal form
I_rho (+) 0; we decide each rho = 0..4 separately.  F2 shadow only."""
import z3, json, time, sys
N=4; R=range(N)
def run(rho, timeout_ms):
    s=z3.Then('simplify','bit-blast','tseitin-cnf','sat').solver(); s.set('timeout',timeout_ms)
    A=[[ (x==y and x<rho) for y in R] for x in R]
    B=[[z3.Bool(f"B{x}{y}") for y in R] for x in R]
    C=[[z3.Bool(f"C{x}{y}") for y in R] for x in R]
    D=[[z3.Bool(f"D{x}{y}") for y in R] for x in R]
    t=[[[[z3.Bool(f"t{n}_{x}_{p}_{q}") for q in range(2)] for p in range(2)] for x in R] for n in range(4)]
    for x1 in R:
        for x2 in R:
            for x3 in R:
                for x4 in R:
                    parts=[]
                    if A[x1][x2]: parts.append(B[x3][x4])
                    parts.append(z3.And(C[x2][x3],D[x4][x1]))
                    for i in range(2):
                        for j in range(2):
                            for a in range(2):
                                for b in range(2):
                                    parts.append(z3.And(t[0][x1][i][b],t[1][x2][i][a],t[2][x3][j][a],t[3][x4][j][b]))
                    acc=parts[0]
                    for p in parts[1:]: acc=z3.Xor(acc,p)
                    s.add(acc==(x1==x3 and x2==x4))
    t0=time.time(); r=s.check(); return str(r), round(time.time()-t0,1)
out={}
for rho in range(5):
    res,sec=run(rho,int(sys.argv[1])); out[rho]=dict(result=res,seconds=sec); print('rho',rho,res,sec,flush=True)
json.dump(out,open('crossing_f2_w2_mixed.json','w'),indent=1)
