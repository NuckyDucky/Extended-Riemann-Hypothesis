# §26.2 local moving intervals

[Boxes31.lean](Boxes31.lean) was checked with L37/Check-SharedLean.ps1 -Source using Lean 4.37.0, stable direct Mathlib imports only. [b5.log](b5.log) exits 0. All five axiom reports list only propext, Classical.choice and Quot.sound. Earlier b1–4 are diagnostic attempts. No independent graph audit.

Source SHA256 3CEADC9C24D7DE434D1E9F37E56F046CC3D487C526748036C419F1DB9CFE72E2

Log SHA256 7CEA5542020D2DC4727312ECE4EF4CD8ACB67980D675475E4E11176265DE650A

For source integration retain a single PrimeOrb.Landau.laplace. Lines 11–14 here are the standalone copy. The remaining namespace is PrimeOrb.Box26. E and G are at 17 and 19. Weights at 79 is the conjunction of both pointwise bounds for each prime, with upper constant 6. For positive c,Q the main results are regular_E (237), regular_G (240), transform_E (243), and transform_G (308). The regularity statements use volume on Ici 0 and growth O(exp(3t)) atTop. Both transform identities hold on Re z > 3 with AnalyticOnNhd ℂ F univ. The multipliers are (exp(a z)−1)/z. The analytic correction is −exp(a z) times the initial integral on (0,a] of the weighted cumulative sum S for E, or of prim E for G.

The strict cutoff in S implements the half-open window by subtraction. Lemma ls (163) proves the prime series transform on Re z > 2 by absolute summability of integrals. Lemma moved (194) treats positive translation. Lemma entire_cut (211) differentiates the compact initial integral using domination. Lemma primitive_lap (262) proves the primitive identity by Fubini.

This supplies the initial identities requested for WindowChoice.tex, lines 203–220. The paper gives the first identity already on Re z > 0. Extension to that larger domain, identification of the prime series with the meromorphic expression and the sign argument belong to the integration stage. No conclusion on the whole of §26.2 follows here.
