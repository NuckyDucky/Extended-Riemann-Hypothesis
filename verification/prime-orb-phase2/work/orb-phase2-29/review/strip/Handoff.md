# Marked strip handoff

Eight files locally passed the shared 4.37.0 checker with the ordered libraries in `../../unexpected/Pin.json` and the successful project dependencies in the order below. Each printed theorem reports only propext, Classical.choice and Quot.sound. For each row the file stem is `OrbStrip` + name + `29`. Append `.lean` for source or the listed suffix for its successful local log. No hosted replay was run here.

| Name | Log suffix | Direct project imports |
| --- | --- | --- |
| Orbit | -b.log | SuperZeta.Reciprocal |
| Center | -a.log | Orbit, MarkedCap |
| Disk | -a.log | Orbit |
| Seed | -b.log | Disk |
| Edge | -b.log | Center, Seed |
| Constants | -b.log | Center, Seed |
| Arc | -a.log | Edge, Constants |
| Support | -c.log | Edge, Constants |

MarkedCap uses the ordinary `work/prime-orb-release28/lean/SuperZeta/Dottie.lean` and QuaternionPaint. The main closed results include both center rays and tips, failure of every larger strip, the two marked seed reductions, a geometric disk contraction via Schwarz, and capture at real part at least 32 with absolute imaginary part at most .51. Constants verifies the numerical bounds and exact neutral derivative. Support proves the projection, interpolation and margin criteria and the first actual interval certificate `verify00` by kernel reduction. The entire strip and sharp rates remain unverified.

## Exact obligations

In `OrbStrip.EdgeBounds.strip` take r = exp(−sin d), R = |p−1/4|, p = sin d + i d, d = cos d in (0,π/2), and T = L exp(−L exp z). On |z−1/4| = R it remains to prove

* |T−1/4| ≤ R when L = i y and 0 ≤ y ≤ r.
* |T−1/4| < R when L = x + i r and 0 < x ≤ 32.

Equivalently `edges_from_tests` uses the two scalar tests on |t| ≤ 4 in the notation of `../../unexpected/MarkedStrip.md`. `OrbStripDeriv29.lean` is an **unchecked** draft of the derivative route for this formulation. `OrbStripWindows29.lean` is a separate **unchecked** draft importing Support, with 13 remaining endpoint certificates extending verify00 to seven horizontal bands from .05 to 3.4. Exclude both from the successful set.

## Analytical route to finish the edges, pending Lean

Write U = L exp z = A+iB, C = 1−sin(d)/2. The checked margin equals 2 exp(A) times the disk slack. It is

G = 2(C exp A − |L|² exp(−A)) + x cos B + y sin B.

The seven bands use the checked gain ≥3.24 |L| per unit increase in A against angular loss ≤|L|. For x ≥ 3.4 the terminal row gives A ≥ 1.7613 + .31(x−3.4) since Re(exp z) ≥ exp(−.61) cos(.86) > .31. The exponential tangent at 1.7613 gives |L| ≤ x+.04 ≤ .6 exp A.

For the tip L = i r, let s = sin d, a = p−1/4 and w = p−z. Then |a−w| ≤ |a| gives Re(a/w) ≥ 1/2 for w ≠ 0. On |w| ≤ 2 the desired reciprocal estimate is |1/(1−exp(−w))−1/w−1/2| ≤ 1/3. Put v = w/2, D = exp v − exp(−v). The third-degree Taylor remainders are ≤ |v|³/12 by Complex.exp_bound' at n = 4. Thus |D| ≥ 1.5 |v| and |v(exp v+exp(−v))−D| ≤ |v|³. Divide by 2vD. Hence Re(a/(1−exp(−w))) ≥ .4. As U+conj p = conj p (1−exp(−w)), the tangent linear part of G at (−s,d) is at least 4r · .4 · |U+conj p|². It also gives A+s ≥ −d(B−d)/(4−s) ≥ −.20 using 0 ≤ B ≤ 1.56. The negative quadratic remainders from exp(−A) and sin B cost at most r exp(.20)(A+s)² and r(B−d)²/2. This proves weak inclusion at the tip on paper.

For y ≤ r on the left write exp z = u+i v. If v < 0 use A ≥ 0, B ∈ [0,1.56]. Otherwise subtract (y/r) times the tip margin. The difference is at least (r−y)[2C exp(−rv)/r + 2y exp(rv) − yu], nonnegative by AM–GM and u ≤ 3.1. For 0 < x ≤ .05 on top compare with the tip by first keeping norm r in the radial term. Its gain ≥3.24 r u x pays for the angular changes r|v|x and x²|v|, and the extra norm cost 2x² exp(−A). Use cos(ru) ≥ 0, |v| ≤ 1.2u, u ≥ .31 and A ≥ −s−.20. These estimates are prospective proofs. No queue jobs remain from this handoff.
