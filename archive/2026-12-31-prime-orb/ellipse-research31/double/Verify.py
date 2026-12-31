"""Direct representation counts and read-only verification of both saved modules."""
from pathlib import Path
from hashlib import sha256
from math import isqrt
import json,re
if not __debug__: raise ValueError("Assertions must be enabled")
root=Path(__file__).resolve().parent
def load(path):return json.loads(Path(path).read_text("utf-8-sig"))
def digest(path):return sha256(Path(path).read_bytes()).hexdigest()
link=load(root/"Links.json")
man=Path(link["manifest"])
assert digest(man)==link["sha256"]
mf=load(man)
assert mf["revision"]==link["revision"] and mf["toolchain"]=="4.37.0"
reports={}
for name,wf,log,libs,count in [
 ("Double31","Workflow.json","Check2.log","Libs.json",18),
 ("Families31","FamiliesState.json","Families2.log","ConsumerLibs.json",10)]:
    file=root/(name+".lean")
    w=load(root/wf)
    cap=Path(w["evidence"]["capture"])
    r=load(cap)
    assert digest(file)==r["sha256"]==w["source_sha256"]==mf["source"][file.name]
    assert r["libraries"]==load(root/libs)
    assert digest(cap)==w["receipt"]["sha256"]==mf["evidence_files"][name+"/0-receipt.json"]
    for part,h in r["parts"].items():
        obj=Path(link["artifact_path"])/part
        pool=man.parent.parent/"objects437"/h[:2]/h
        assert digest(cap.parent/part)==digest(obj)==digest(pool)==h==mf["artifacts"][part]
        assert obj.samefile(pool)
    text=(root/log).read_text("utf-8-sig")
    assert "error" not in text and "sorryAx" not in text
    ax=re.findall(r"^'([^']+)' depends on axioms: \[propext, Classical.choice, Quot.sound\]",text,re.M)
    assert len(ax)==count
    reports[name]={"source":digest(file),"receipt":digest(cap),"object":r["parts"],"log":digest(root/log),"reports":ax}
N=100000
A=[0]*(N+1); B=A.copy()
r=isqrt(2*N)
for x in range(-r,r+1):
    for y in range(-r,r+1):
        a=x*x+x*y+6*y*y
        b=2*x*x+x*y+3*y*y
        if 0<a<=N:A[a]+=1
        if 0<b<=N:B[b]+=1
T=[0]*(N+1)
prime=[True]*(N+1)
for p in range(2,N+1):
    if not prime[p]: continue
    for d in range(2*p,N+1,p):prime[d]=False
    if A[p]-B[p]==-2:
        pk=p
        while pk<=N:
            for d in range(pk,N+1,pk):T[d]+=1
            pk*=p
counts={"neither":0,"A":0,"B":0,"both":0}
sq=0
for n in range(1,N+1):
    a=A[n]-B[n];m=A[n]+2*B[n]
    assert a==m if T[n]==0 else 2*a==-m if T[n]==1 else 4*abs(a)<=m
    category="neither" if not m else "A" if T[n]==0 else "B" if T[n]==1 else "both"
    assert bool(A[n])==(category in ("A","both"))
    assert bool(B[n])==(category in ("B","both"))
    counts[category]+=1
    for t in range(1,isqrt(N//n)+1):
        k=n*t*t
        assert bool(A[k] and B[k])==(bool(m) and (T[n]>=2 or T[t]>=1))
        sq+=1
def count(n,leading):
    total=0
    for y in range(-isqrt(4*leading*n//23),isqrt(4*leading*n//23)+1):
        delta=4*leading*n-23*y*y
        z=isqrt(delta)
        if z*z==delta:total+=sum((v-y)%(2*leading)==0 for v in {z,-z})
    return total
seeds=[[6,3,3],[10,3,31],[14,3,127],[15,31,151],[16,3,257],[22,3,683],[25,31,601],[26,3,8191],[35,31,71],[58,3,233],[63,73,127],[65,31,8191],[74,3,1777],[86,3,9719],[91,127,8191],[106,3,6361],[117,73,8191],[118,3,2833],[119,127,239],[145,31,233],[146,3,439]]+[[23,47,178481]]
for d,p,q in seeds:
    assert (2**d-1)%(p*q)==0
    for r in (p,q):
        assert all(r%i for i in range(2,isqrt(r)+1))
        assert (count(r,1),count(r,2))==(0,2)
rows=[]
for t in range(1,6):
    for factor in (1,89):
        n=8388607*t*t*factor
        a,b=count(n,1),count(n,2)
        assert bool(a)==bool(b)==(factor==1)
        rows.append([n,a,b])
print(json.dumps(dict(reports=reports,cutoff=N,classification=counts,square_pairs=sq,seeds=seeds,examples=rows),indent=2))
