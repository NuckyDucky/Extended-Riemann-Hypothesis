"""Check only the new unequal-alphabet integer margins in the written argument."""
from pathlib import Path
import json
here = Path(__file__).resolve().parent
tables = json.loads((here.parent/"flags-join"/"Constants.json").read_bytes())
selected = {86:37,58:27,25060:7286,2246:749,241705:65132,81866:22775}
for t in tables:
    U, V = 2**t["u"], 4**(t["e"]+1)
    D = 4000*U*V
    b, C = t["b"], selected[t["C"]]
    h = C-b-1
    assert h > 0
    margins = []
    for row in t["details"]:
        k,L,R = row["k"],row["L"],row["R"]
        assert k>0 and 2*k <= U*V
        assert (b+2)*k*(V*R+4000) <= b*D
        A,B,M = 4*L*U**2*V, k*(k+1)*R*V, 4000*k*k
        H = 2*(2*h+b+1)*k*D
        margin = H-2*(h+b+4)*A-(2*h+b+5)*B-2*h*M
        assert margin>0
        margins.append(margin)
    print("Prior C",t["C"],"b",b,"new h",h,"new C",C,"phases",len(margins),"least strict integer margin",min(margins))
