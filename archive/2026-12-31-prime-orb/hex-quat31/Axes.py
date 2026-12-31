"""Exact tests for F(N + i*I + j*J) with two independent directions.
All arithmetic in rational Hamilton quaternions. Run python -B Axes.py.
"""
from hankel.Check import Q, inverse, dot
import json
if not __debug__: raise RuntimeError("Enable assertions")
one=Q(1)
zero=Q()
I,J,K=Q(0,1),Q(0,0,1),Q(0,0,0,1)
assert I*J==K and J*I==-K
p=[I,one+I,one-I]
r=[-J,one+J,Q(2)-J]
q=[I+J+K,one+J,K-one]
a=[one+J,I+K,one-K]
b=[I-K,J,K+Q(2)]
inds=range(3)
def F(x):
    n,i,j,k=x
    assert all(y.denominator==1 and y>=0 for y in (n,i,j)) and k==0
    return sum(((p[t]**int(i))*a[t]*(q[t]**int(n))*b[t]*(r[t]**int(j)) for t in inds),zero)
def block(n):return [[F(Q(n,i,j,0)) for j in inds] for i in inds]
def mm(x,y):return [[dot(row,col) for col in zip(*y)] for row in x]
def diagonal(M):
    assert all(M[i][j]==zero for i in inds for j in inds if i!=j)
    return [M[i][i] for i in inds]
V=[[x**i for x in p] for i in inds]
W=[[x**j for j in inds] for x in r]
previous=None
for n in [0,1,6,12]:
    A,B=block(n),block(n+1)
    L,R=mm(B,inverse(A)),mm(inverse(A),B)
    assert previous is None or previous==(L,R)
    previous=L,R
    xs=diagonal(mm(mm(inverse(V),L),V))
    ys=diagonal(mm(mm(W,R),inverse(W)))
    for t in inds:
        assert a[t].inv()*xs[t]*a[t]==b[t]*ys[t]*b[t].inv()==q[t]
    assert A[0][2]!=A[1][1]
print(json.dumps(dict(planes=2,modes=3,starts=[0,1,6,12],calibrated_nodes=12,
                      order_consistent=True,genuine_two_axis=True)))

