# Reading Liu (hexagon preprints, Dec 2026) against the cap work — 2026-12-23

Source PDFs are in ~/Downloads (page images, no text layer).

| File | Title | Pages |
|---|---|---|
| liu-1 | On a complete written proof of ERH for Dedekind zeta functions (2612.04369) | 1232 |
| liu-2 | Zero-free half-plane … via cubic and sextic metaplectic covers (2612.04021), b* ≈ 0.8628 | 121 |
| liu-3 | Zero-free half-plane … and the quasi-RH (2612.03527), 13/15 | 41 |
| liu-4 | On a complete written proof of abc over Q (2612.03616), contents page only | 1 |
| source1 | Two alternative proofs of Artin holomorphy and ERH (2612.02665v2) | 261 |
| source2 | Alternative proof of ERH via Frobenius correlations (2612.02752) | 15 |

## Key pages (liu-1)
- p16–17: weight a_c(p), kernel W(y) = ∫_0^y (1−(1−u)_+^4)/u du, Input 1.1 (2): one-sided bound
  Σ a_c(p) log p (K_{m²}(p) − K_{vm²}(p)) ≤ (4/d) log q + O((log m)^N/m), at completely split q,
  m^{2A−1} ≤ q ≤ m^{2B}, a common v ∈ [q(1−6/m), q(1−4/m)] for all c.
- p19–20: "no room … for a fixed relative loss in the coefficient of log N0".
- p21: (2)/4 is exactly an average over dilations r of short sums over 1 ≤ rp/m² ≤ v,
  against dμ = b(r)dr/(4r), mass one. The Mellin transform has no zeros for |Re z| < 1.
- p33–34 §1.7: Scott's argument [44]. Theorem 91.2 gives the obstruction of [44, Def 7.5, Thm 7.6]
  with A = 1106, D = 3. The fit is excluded at *every* large width, where [44] needs only arbitrarily large widths.
  His parameters are b = q^h, m = b^J, X = m²b^100, T_h = log q/d + b/m (= our BandExcess threshold).
  The force/cap pair is: ∃h0 ∀h≥h0 ∃s ∃g≠1 ∀a, B ≥ T_h versus ∀h1 ∃h≥h1 ∀s ∀g ∃a, B < T_h.
- p1223 Lemma 115.A: M(z) = 24/((1+z)²(1−z)(2−z)(3−z)), with M(0) = 4.
- p1227 §117: one-sided bounds for U = S_K and U = nS_Q − S_K (subgroup and complement)
  give two-sided bounds on R_K. Chaining split primes t_{j+1} = t_j + log q_j covers all t.
- Arithmetic side: the proof of Input 1.1 rests on the four-variable tensor inequality (Thm 91.2).
  OPENAI/tensor: yes, at the arithmetic step. Part X (analytic) uses only Hecke.

## source2 p2: "Why the sum over the group comes first"
An upper bound on each centred sum q_c gives nonnegative C − q_c. The Laplace transform of their sum
involves only −ζ'_Q/ζ_Q. Positivity then gives convergence for the sum, and so for each term.
