"""Check selected public comparison lemmas with our Lean 4.35 Mathlib pin."""
from concurrent.futures import ThreadPoolExecutor, wait, FIRST_COMPLETED
from pathlib import Path
import hashlib
import json
import os
import re
import subprocess
import sys
import time
import graphlib

here = Path(__file__).resolve().parent
upstream = Path("comparison-upstream").resolve()
assert subprocess.check_output(["git","-C",upstream,"rev-parse","HEAD"]).decode().strip() == "0a7d702ba75db81ba09de7600adeefcd637588c1"
source = upstream / "lean"
output = Path(os.environ["RUNNER_TEMP"]) / "comparison-olean"
evidence = Path(os.environ["RUNNER_TEMP"]) / "comparison-evidence"
evidence.mkdir(exist_ok=True)
output.mkdir(exist_ok=True)
lib = [str(Path(p).resolve()) for p in os.environ["LEAN_PATH"].split(os.pathsep) if p]
env = dict(os.environ, LEAN_PATH=os.pathsep.join([str(output),*lib]))
prefix = Path(subprocess.check_output(["lean","--print-prefix"]).decode().strip())
lean = prefix / "bin/lean"
version = subprocess.check_output([lean,"--version"]).decode().strip()
assert "4.35.0" in version and "eb6cafb7290e8bd5f2937522d8d804f58f02bafc" in version
print(version)
ns = "OAI.NumberTheory.ExtendedRiemannHypothesis."
groups = {
    "primes":["Primes.Theorem","Primes.Digit.Exists","Comparison.CriticalLine"],
    "arithmetic":["Activation.Theorem"],
    "geometry":["Comparison.UnboundedGain"],
    "strip":["LFunction.CriticalStrip"],
    "abc":["OAI.NumberTheory.ABC.Main","OAI.NumberTheory.ABC.Rational.Reduction",
           "OAI.NumberTheory.ABC.FiniteObstruction"],
    "hoffman":["OAI.NumberTheory.Transcendence.MixedTate.HoffmanBasis"],
}
names = {
    "primes":["Primes.primeTarget","hasDigitPrimes","critical_line_of_comparison"],
    "arithmetic":["arithmeticBound"],
    "geometry":["gainLowerBound"],
    "strip":["heckeCriticalStrip_of_criticalLine","artinCriticalStrip_of_criticalLine",
             "CriticalLine.riemannHypothesis"],
    "abc":["OAI.NumberTheory.ABC.abc.variants.lt_constant_mul",
           "OAI.NumberTheory.ABC.Rational.reduction","OAI.NumberTheory.ABC.finite_obstruction"],
    "hoffman":["OAI.NumberTheory.Transcendence.MixedTate.Hoffman.algebraicIndependent_pi_oddZeta"],
}
group = sys.argv[1]
def qualify(t):
    return t if t.startswith("OAI.") else ns+t
targets = [qualify(x) for x in groups[group]]
def sha(b):
    return hashlib.sha256(b).hexdigest()
def path(base,n,ext):
    return base/(n.replace(".","/")+ext)
patches = json.loads((here/"port435.json").read_text())
for n,patch in patches.items():
    assert re.fullmatch(r"OAI\.[\w.]+",n)
    p=path(source,n,".lean")
    body=p.read_bytes()
    assert sha(body)==patch["before"]
    text=body.decode()
    for start,end,replacement in reversed(patch["edits"]):
        text=text[:start]+replacement+text[end:]
    assert sha(text.encode())==patch["after"]
    p.write_bytes(text.encode())
graph={}
queue=targets.copy()
while queue:
    n=queue.pop()
    if n in graph:
        continue
    assert re.fullmatch(r"OAI\.[\w.]+",n)
    txt=path(source,n,".lean").read_text()
    graph[n]=set(re.findall(r"(?m)^\s*(?:(?:public|meta)\s+)*import\s+(?:all\s+)?(OAI[\w.]+)",txt))
    queue.extend(graph[n])
assert ns+"Main" not in graph and ns+"FormalConjectures" not in graph
order=list(graphlib.TopologicalSorter(graph).static_order())
print(group,"modules",len(order),flush=True)
def compile_module(n):
    p=path(source,n,".lean")
    out=path(output,n,".olean")
    out.parent.mkdir(exist_ok=True,parents=True)
    start=time.monotonic()
    memory=[] if n==ns+"Resonance.Pulse" else ["-M9200"]
    r=subprocess.run([lean,"-j2",*memory,"--tstack=65536","-DautoImplicit=false","-o",out,
        p.relative_to(source)],cwd=source,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,timeout=700)
    rec={"exit":r.returncode,"source":sha(p.read_bytes()),"seconds":round(time.monotonic()-start,3)}
    if r.stdout:
        (evidence/(n+".log")).write_bytes(r.stdout)
    if b"uses 'sorry'" in r.stdout or b"sorryAx" in r.stdout:
        raise ValueError(n)
    if r.returncode:
        print(n,r.stdout.decode(errors="replace")[:3500],flush=True)
    else:
        rec["object"]=sha(out.read_bytes())
    return rec
ok=set()
bad=set()
blocked=set()
todo=set(order)
results={}
flight={}
with ThreadPoolExecutor(3) as pool:
    while todo or flight:
        for n in order:
            if n not in todo:
                continue
            if graph[n] & (bad|blocked):
                blocked.add(n)
                todo.remove(n)
            elif len(flight)<3 and graph[n]<=ok:
                todo.remove(n)
                flight[pool.submit(compile_module,n)]=n
        if not flight:
            assert not todo
            break
        for f in wait(flight,return_when=FIRST_COMPLETED)[0]:
            n=flight.pop(f)
            results[n]=f.result()
            (ok if not results[n]["exit"] else bad).add(n)
            if len(results)%30==0:
                print("compiled",len(ok),"errors",len(bad),"blocked",len(blocked),flush=True)
        (evidence/"progress.json").write_text(json.dumps({"results":results,"blocked":sorted(blocked),"bad":sorted(bad)},indent=1))
print("result",len(ok),"errors",sorted(bad),"blocked",len(blocked),flush=True)
if bad or len(ok)!=len(graph):
    sys.exit(1)
audit=evidence/"Audit.lean"
audit.write_text("".join(f"import {n}\n" for n in targets)+"".join(f"#print axioms {qualify(x)}\n" for x in names[group]))
r=subprocess.run([lean,"-j2",audit],env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
(evidence/"axioms.log").write_bytes(r.stdout)
print(r.stdout.decode(),flush=True)
r.check_returncode()
reports=re.findall(r"depends on axioms:\s*\[([^\]]+)\]",r.stdout.decode())
assert len(reports)==len(names[group])
assert all(set(x.strip() for x in r.split(","))<={"propext","Quot.sound","Classical.choice"} for r in reports)
r=subprocess.run([prefix/"bin/leanchecker","OAI"],env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
(evidence/"replay.log").write_bytes(r.stdout)
print(r.stdout.decode(errors="replace")[-1500:],flush=True)
r.check_returncode()
print("PUBLIC_COMPARISON_REPLAY_PASS",group,len(graph),flush=True)
