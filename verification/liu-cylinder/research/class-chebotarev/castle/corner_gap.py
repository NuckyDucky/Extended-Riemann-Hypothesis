"""Cylinder corners under the castle dynamics.
Start four orbits at (P0, Q0) = (c, 1) for the quaternion corners c = i, j, -i, -j (Liu's square:
strict four-point gap 4 - 2*sqrt(2), normalized sqrt(2)-1).  Iterate F_L and track the four-point
gap of the Euclidean distances between the four states (P_n, Q_n) in H^2, and a time-averaged version."""
import numpy as np, math, json
def qmul(a,b):
    a0,a1,a2,a3=a; b0,b1,b2,b3=b
    return np.array([a0*b0-a1*b1-a2*b2-a3*b3, a0*b1+a1*b0+a2*b3-a3*b2, a0*b2-a1*b3+a2*b0+a3*b1, a0*b3+a1*b2-a2*b1+a3*b0])
def qexp(q):
    a=q[0]; v=q[1:]; r=np.linalg.norm(v); s=1.0 if r==0 else math.sin(r)/r
    return math.exp(min(a,700))*np.concatenate([[math.cos(r)],s*v])
def F(L,P,Q): return qexp(qmul(L,Q)), qexp(qmul(-L,P))
def gap(X):
    d=lambda u,v: np.linalg.norm(X[u]-X[v])
    return d(0,2)+d(1,3)-max(d(0,1)+d(2,3), d(0,3)+d(1,2)), d(0,2)+d(1,3)
corners=[np.array(c,float) for c in ([0,1,0,0],[0,0,1,0],[0,-1,0,0],[0,0,-1,0])]
d=0.7390851332151607
cases={'fold L*=i e^{-sin d}':[0,math.exp(-math.sin(d)),0,0],'L=0.3+0.8i':[0.3,0.8,0,0],
       'L=-0.45+0.5i':[-0.45,0.5,0,0],'L=0.1+1.1i':[0.1,1.1,0,0],'L=0.6i':[0,0.6,0,0]}
out={}
for name,L in cases.items():
    L=np.array(L,float); S=[(c.copy(),np.array([1.0,0,0,0])) for c in corners]
    rows=[]; avgD=np.zeros((4,4)); navg=0
    for n in range(0,3001):
        X=[np.concatenate([P,Q]) for P,Q in S]
        if n in (0,1,2,5,10,20,50,100,1000,3000):
            g,s=gap(X); perpj=np.linalg.norm(S[1][0][2:])+np.linalg.norm(S[1][1][2:])
            rows.append((n,round(g,6),round(g/s if s>0 else 0,6),f"{perpj:.2e}"))
        if n>=2000:
            for u in range(4):
                for v in range(4): avgD[u,v]+=np.linalg.norm(X[u]-X[v])
            navg+=1
        try: S=[F(L,P,Q) for P,Q in S]
        except (ValueError,OverflowError): rows.append((n,float("nan"),float("nan"),"escaped")); break
    avgD/=navg
    ga=avgD[0,2]+avgD[1,3]-max(avgD[0,1]+avgD[2,3],avgD[0,3]+avgD[1,2])
    out[name]=dict(timeline=rows,time_avg_gap=round(float(ga),6),d13_avg=round(float(avgD[1,3]),3),d02_avg=round(float(avgD[0,2]),3))
    print(name); [print('  n=%5d gap=%+.6f normalized=%+.6f |perp of j-orbit|=%s'%r) for r in rows]
    print('  time-averaged (n=2000..3000) gap = %+.6f   avg d(j,-j)=%.3g  avg d(i,-i)=%.3g'%(ga,avgD[1,3],avgD[0,2]))
json.dump(out,open('corner_gap.json','w'),indent=1)
