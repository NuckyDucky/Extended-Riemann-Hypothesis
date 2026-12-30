"""Substitution lemma (i) at m = 1 with q chosen on an intersection of determinantal loci in P^7.
Over an algebraically closed field, loci {q : rank(linear matrix in q) <= rho} have positive Porteous class
s_rect(1^a) H^codim, so any family with total expected codimension <= 7 meets (Fulton's refined intersection).
Contributions at m = 1 (Q = span q):
  H block (h terms):        z += rho_H,              codim (8 - rho_H)(h - rho_H)   [rows N_i^T q]
  each (2,1) term:          z += 2 sigma,            codim (4 - sigma)(2 - sigma)   [rank of (gamma_0 q, gamma_1 q)]
  each (1,2) term:          W += 4, or 2 with codim 3 (gamma(q) rank <= 1, restriction B)
  each V term:              W += 1
Excluded if 8 - z > W.  Search all choices, both orientations."""
import itertools, json, os
here = os.path.dirname(os.path.abspath(__file__))
ex = json.load(open(os.path.join(here, 'results', 'exclusions.json')))
open_classes = [eval(k) for k, v in ex.items() if not v]
def best(h, x21, x12, v):
    sols = []
    rhoH_opts = [(r, (8 - r) * (h - r)) for r in range(0, h + 1)] if h else [(0, 0)]
    for rH, cH in rhoH_opts:
        for sig in itertools.product(range(3), repeat=x21):
            csig = sum((4 - s) * (2 - s) for s in sig)
            for nB in range(x12 + 1):
                codim = cH + csig + 3 * nB
                if codim > 7: continue
                z = rH + 2 * sum(sig)
                W = 4 * (x12 - nB) + 2 * nB + v
                if 8 - z > W:
                    sols.append(dict(rhoH=rH, sigma=list(sig), restrictB=nB, codim=codim, z=z, W=W))
    return sols
closed = {}
for c in open_classes:
    a, b, cc, d = c
    for orient, t in (("as-is", (a, b, cc, d)), ("mirror", (d, cc, b, a))):
        s = best(*t)
        if s:
            closed[str(c)] = dict(orient=orient, **s[0]); break
print(f"{len(open_classes)} open classes; closed by m=1 degeneracy loci: {len(closed)}")
for k, v in closed.items(): print(" ", k, v)
json.dump(closed, open(os.path.join(here, 'results', 'degeneracy_m1.json'), 'w'), indent=1)
