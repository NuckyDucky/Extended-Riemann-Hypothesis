"""Extract every price consumer on a path to the chosen area input from the archived joined graph."""
from pathlib import Path
import sys
from functools import lru_cache
here = Path(__file__).resolve().parent
sys.path.insert(0, str(here.parents[1]/"prime-orb-release28/docs/preprints/2026-12-28"))
import CheckRetained as r
g = r.load(True)
base = 'OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.'
wide = '--wide' in sys.argv[1:]
keys = ('area_cons_closed',) if not wide else (
    'area_append_closed','area_cons_zero','wedge_flip','wedge_add','area_singleton',
    'wedge_self','wedge_neg','area_cons','area_cons_closed','area_append','area_cycle',
    'area_reverse','wedge_zero','area_concat_zero','sum_map_neg','area_map_neg',
    'area_map_ite_filter','area_replicate_zero')
roots = {g.ids[base+k] for k in keys}
domain = g.visit(["PrimeOrb.Direct.pair_by_energy"])
active = set(roots)
while True:
    extra = {i for i in domain - active if any(j in active for j in g.full[i])}
    if not extra:
        break
    active |= extra
@lru_cache(None)
def mark(i):
    if i in roots:
        return True
    deps = [j for j in g.full[i] if j in active and mark(j)]
    if deps:
        print(g.records[i][1], g.records[i][2], 'type' if any(d in g.types[i] for d in deps) else 'value',
              " <-- ", *[g.records[d][1] if wide else g.records[d][1].split('.')[-1]
                         for d in deps],sep='\t')
    return bool(deps)
mark(g.ids["PrimeOrb.Direct.pair_by_energy"])
