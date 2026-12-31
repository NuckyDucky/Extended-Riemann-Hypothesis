"""Post-fit affine channel diagnostic. Consumes only saved observations and fits."""
import json, hashlib
from pathlib import Path
from flint import arb, acb, ctx
assert __debug__
ctx.dps=250
ctx.threads=1
I=acb(0,1)
base=Path(__file__).resolve().parent
read=lambda path:json.loads((base/path).read_text(encoding="utf-8-sig"))
sha=lambda path:hashlib.sha256((base/path).read_bytes()).hexdigest()

def invert(t,j):
    D=2*I*(arb.pi()*(j+1)).log()
    w=D.exp()/t
    assert w.real>0
    return ((w.log(analytic=True)-D)/(-2*I)).exp()

def affine(head,inner,outer,q_inner,q_outer):
    # No flags, labels or filter constants enter the reconstruction.
    J0,J1=head-inner,inner-outer
    t0,t1=-q_inner/J0,(q_inner-q_outer)/J1
    assert abs(t0)<arb(".4")<abs(t1)<arb(".5")
    U0,U1=invert(t0,0),invert(t1,1)
    assert U0.real>0 and U1.real>0
    v0,v1=J0*U0.sqrt(analytic=True),J1*U1.sqrt(analytic=True)
    lag=(v1-v0)/(t1-t0)
    return v0-lag*t0,lag,U0,U1

def load_fit(row):
    return affine(*(acb(*row[k]) for k in ("head","K_in","K_out","qK_in","qK_out")))

files=["Results640.json","Results760.json"]
a,b=[read(f) for f in files]
for item in a,b:
    assert item["script"]==sha("Experiment.py") and len(item["trials"])==15
    for name,digest in item["inputs"].items():
        assert sha("../"+name)==digest

benchmark=read("../Unit760.json")
assert benchmark["script"]==sha("../Unit.py") and benchmark["data"]==sha("../data/All.json")
fr={}
for x,y in zip(a["trials"],b["trials"]):
    key=(x["M"],x["r"],x["stream"])
    assert key==(y["M"],y["r"],y["stream"])
    for z in ("head","K_in","K_out","qK_in","qK_out","jump_K","jump_qK","response","phase","naive","isolated_pole"):
        assert acb(*x[z]).overlaps(acb(*y[z]))
    for z in ("phase_error","naive_error","cosine_residual","naive_residual","unique_cosine_radius"):
        assert arb(x[z]).overlaps(arb(y[z]))
    fits=load_fit(x),load_fit(y)
    assert all(x0.overlaps(y0) for x0,y0 in zip(*fits))
    fr[key]=fits[1]
assert len(fr)==15
# Only the scoring step uses the known generating coefficients.
expected={'clean':(1,0),'gain':(2+I,0),'lag_and_edits':(2+I,1-I)}
out=[]
for y in b["trials"]:
    M,r,s=y["M"],y["r"],y["stream"]
    g,h,u,v=fr[M,r,s]
    assert v.overlaps(acb(*y["phase"]))
    assert abs(u.cos()+u)<arb("1e-6") and abs(v.cos()-v)<arb("1e-6")
    if s=='clean':
        trial=next(t for t in benchmark['trials'] if t['height']==M and t['degree']==r)
        for u1,node in zip((u,v),trial['modes']):
            assert u1.overlaps(acb(*node['phase']))
    a0,a1=expected[s]
    e0,e1=abs(g-a0),abs(h-a1)
    print(M,r,s,e0.str(9),e1.str(9))
    if M==320 and r==10:
        assert max(e0.abs_upper(),e1.abs_upper())<arb("1e-76")
    out.append(dict(M=M,r=r,stream=s,gain=[g.real.str(105),g.imag.str(105)],
             lag=[h.real.str(105),h.imag.str(105)],gain_error=e0.str(16),lag_error=e1.str(16),
             first_residual=abs(u.cos()+u).str(14),second_residual=abs(v.cos()-v).str(14)))
report=dict(paired=len(fr),benchmark_pairs=5,files={p:sha(p) for p in [*files,'Verify.py','../Unit760.json']},reconstruction=out)
(base/"Verified.json").write_text(json.dumps(report,indent=2)+"\n",encoding="ascii")

