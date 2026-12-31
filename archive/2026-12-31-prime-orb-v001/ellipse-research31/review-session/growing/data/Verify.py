"""Hash validation, radius tests, and all overlapping full-node checks."""
import json
import hashlib
from pathlib import Path
from flint import acb, arb, ctx, __version__

if not __debug__:
    raise RuntimeError("Enable Python assertions")
ctx.dps = 760
ctx.threads = 1
here = Path(__file__).resolve().parent
session = here.parent.parent
pins = {
    "growing/data/All.py":"eef46819c34e2d53f5ea700d0f10a381207e3464a846e89fb36f61f4f0a51316",
    "growing/data/All.json":"0994d52583a25ad3d824fa9d65974a8f5d23b9ad9dd1f247d685635c710b4278",
    "recheck/Direct.py":"dc13a63fe04bcb948ec4a592038c2bb2691697a4819d50063b9924aa7831934b",
    "recheck/Direct.json":"9fa5b7dbd74e2974cae83b94e184b7ce96b7b2b1fae4f72b8ddf080b75b0eaec",
    "quadrature/Samples480.json":"b9f6ace498bf4b8d3e8d7de3567fea80239b7afcab8aa70ccee93405acda0fb6",
}
for name,digest in pins.items():
    assert digest == hashlib.sha256((session/name).read_bytes()).hexdigest(),name

def read(name):
    return json.loads((session/name).read_text(encoding="ascii"))

all_data = read("growing/data/All.json")
assert all_data["source"]==pins["growing/data/All.py"]
assert all_data['flint']==__version__=="0.9.0"
assert [all_data[key] for key in ["m","L","B","K","ctx_dps"]]==[1000,6,7,145,700]
assert [entry['T'] for entry in all_data["readings"]]==list(range(321))
F = [acb(*entry['value']) for entry in all_data["readings"]]
assert all(z.is_finite() and abs(z)>0 for z in F)
assert F[0].imag.contains(0) and F[0].real>0
assert all(z.rad()<arb(10)**-155 for z in F)
assert all(z.rad()<arb(10)**-340 for z in F[:154])

D = read("recheck/Direct.json")
assert D["source"]==pins["recheck/Direct.py"]
Q = read("quadrature/Samples480.json")
checks = []
for data, expected in [(D,list(range(154))), (Q,[*range(141,147),*range(200,213)])]:
    assert [entry['T'] for entry in data['readings']]==expected
    for entry in data["readings"]:
        T = entry['T']
        z = acb(*entry['value'])
        assert z.contains(F[T]),T
    checks.append(len(expected))

def summarize(a,b):
    t = max(range(a,b+1),key=lambda x: F[x].rad())
    return dict(first=a,last=b,maximum_at=t,maximum_radius=F[t].rad().str(14))
summary = dict(hashes=pins,counts=checks,distinct_heights_compared=167,
               all_contained=True,readings=len(F),
               bounds=[summarize(a,b) for a,b in [(0,0),(0,153),(0,212),(0,320)]])
print(json.dumps(summary,indent=2))
(here/"Verification.json").write_text(json.dumps(summary,indent=2)+"\n",encoding="ascii")

