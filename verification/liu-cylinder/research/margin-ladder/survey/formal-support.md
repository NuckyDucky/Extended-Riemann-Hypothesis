# Formal support for the analytic input of Theorem R

Survey of ~\ERH-Local, 23 December 2026. Read only. VERIFIED means the statement was read in source, or confirmed by a receipt or olean. INFERRED means it was not checked.

**Headline.** The project already has a Lean 4.37 proof of the reverse direction for split primes. The statement is: "zero-free half-plane Re z > β for the Dedekind continuation ⇒ |d·Σ_{p≤m split} log p − m| ≤ C m^t for every t ∈ (β,1)". The proof is GreenGridStrip + GreenGridContour + FieldPolynomial. It was built for GreenGridDecay and was never linked to Theorem R. A composed bridge in this folder checks with no new axioms (see §3).

## 1. Candidates, ranked by usefulness

### 1. GreenGrid.mass_bound / score_bound / logDeriv_strip / strip_data (VERIFIED)
- Source: ERH-Local\work\lean-night\quaternion\forward\GreenGridStrip.lean:15, :107, :140, :156.
- Olean and receipt: work\lean-night\local\quaternion\GreenGridStrip-81c8f12becce7debfe357d7d\ (receipt mathlib b19a33db, compiler 8ace68f; build.log reports axioms [propext, Classical.choice, Quot.sound]). This is 4.37.
- Statement (variables at :100): `[IsGalois ℚ K] (hβ : 1/2 ≤ β) (hb : β < 1) (nz : ∀ z, β < z.re → g z ≠ 0) (hg : IsContinuation K g) (growth : …polynomial…)`. Conclusion: `theorem mass_bound (ht : β < t) (ht₁ : t < 1) : ∃ C ≥ 0, ∀ m : ℕ, 1 ≤ m → |mass K m - m| ≤ C * (m:ℝ)^t`. Here `SplitPrefix.mass K m = d * Σ_{p≤m, p splits completely} log p`.
- `logDeriv_strip`: zero-free on Re > β plus polynomial growth ⇒ ‖logDeriv g w‖ ≤ C(1+log(1+|Im w|)) on a ≤ Re w ≤ 4−a. The proof is Borel–Carathéodory on a disk narrowed to stay right of β.
- Plugs in: this is the θ premise of Theorem R for **g = 1** in K. It is also the plain Chebyshev θ when K = ℚ, so it discharges the ℚ-guard input. The exponent is x^t, which is stronger than C x^β log²x with β := t. Theorem R's inequality is strict, so pick t in between.
- Still missing: the hypothesis `nz` (the ladder supplies it), and the case g ≠ 1.
- Effort: done. See the bridge in §3.

### 2. GreenGrid.Contour.Data + strictPrefix_main_term (VERIFIED)
- Source: work\lean-night\quaternion\forward\GreenGridContour.lean:18, :98, :185, :225.
- Olean: GreenGridContour-88648d208ff6465566d2376f (4.37).
- `structure Data (β) (coeff) (regular)` has these fields: floor 1/2 ≤ β; summable and series_eq on Re > 1, with LSeries = regular + 1/(z−1); regular analytic on Re > β; and a log bound on a ≤ Re ≤ 3/2.
- Conclusion: `strictPrefix_main_term : β < t → t < 1 → ∃ C ≥ 0, ∀ x ≥ 2, ‖rationalStrictPrefix coeff x - x‖ ≤ C * x^t`.
- What it is: a fully proved Perron contour shift with a sharp cutoff, for any Dirichlet series with unit residue at 1. It generalizes RationalShortPerron (below) from the line 1/2 to β.
- Plugs in: this is the generic engine. Any coefficient sequence whose Dirichlet series satisfies Data gets a θ bound. Examples are the total Dedekind von Mangoldt sum and a Hecke L log-derivative.
- Effort: none. You only need to build `Data` instances.

### 3. FieldPolynomial.growth / bounded_completed / bounded_regular (VERIFIED)
- Source: CHECKPOINTS\ERH-consolidation-20261213-0637Z\readback-fce55b170e\verification\cylinder-channels\comparison\source\FieldPolynomial.lean:13, :39, :63.
- 4.37 olean: work\lean-night\local\quaternion\field-polynomial-B4A6…\lib.
- Statement: `growth (hg : IsContinuation K g) : ∃ A n, 0 < A ∧ ∀ z, 1/2 < z.re → z.re < 7/2 → ‖g z‖ ≤ A * (1+‖z‖)^n`.
- How it is proved: the mixed-theta Λ₀ is bounded in the strip; there is a gamma reciprocal strip bound; and `polynomial_of_edges` is a Phragmén–Lindelöf-type step (VerticalTransfer, in L37\day19\joint-project20\lib).
- Plugs in: it discharges the `growth` hypothesis of item 1 for every number field K. This was the classical gap ("Lagarias–Odlyzko needs growth").
- Effort: done.

### 4. Supporting chain inside items 1–3 (VERIFIED, all 4.37 oleans in unified20 or local quaternion dirs)
- `FieldGrowth.center_lower` (comparison/source/FieldGrowth.lean:34): |g| ≥ b > 0 on Re = 2.
- `FieldGrowth.logDeriv_strip` (:75): the RH-line version.
- `GaussianLogDerivativeDisk.logDeriv_le_disk_buffer` (L37\day19\dirichlet-checked20\lib\GaussianLogDerivativeDisk.lean:44): the generic Borel–Carathéodory/Landau disk lemma, `‖logDeriv f u‖ ≤ (2(r+d)/(R−(r+d))/d)·(log B − log b + 1)`.
- `SuperZetaResearch.RationalShortPerron.PerronPole / strictPrefix_main_term` (dirichlet-checked20\lib\RationalShortPerron.lean:17, :365; olean in unified20): the 1/2-line version of item 2.
- `DirichletSharp.dirichlet_prime_prefix_main_term` (:194): the Dirichlet-character analogue. It needs `DirichletLZerosOnLine`, which DirichletEnergy discharges through `publishedDirichletOnFieldPin`. Check the provenance of that pin before you reuse it.

### 5. Deuring / Hecke infrastructure for individual g ≠ 1 (VERIFIED statements; AxiomMath DedekindZetaZeroFree rev 09afbb4c, Apache-2.0; oleans in unified20\lib\DedekindZetaZeroFree\…)
- `allCharacterFactorization` (integration-20261210\vendor\dedekind-zeta-zero-free\DedekindZetaZeroFree\LFunctions\Dedekind\GaloisCharacterFactorization.lean:20). Statement: for abelian L/K, with ray characters χ_ρ matching `primeArtinValue` at primes, and Re s > 1, `dedekindZeta L s = ∏ ρ, ∑' I, χ ρ I * N(I)^(-s)`.
- `rayCharacterEntire` (…\Hecke\RayCharacterEntireContinuation.lean:13): a nonprincipal ray-class L-function extends to an entire function.
- `dedekindAbelianQuotient` (…\EntireAbelianQuotient.lean:13): ζ_L = g·ζ_K with g entire.
- `abelianFactorization` (AbelianRayCharacterFactorization.lean:62).
- Plugs in: these give Deuring's reduction. Take E = K^⟨g⟩. Then ζ_K = ∏_χ L(s,χ,K/E), every factor with χ ≠ 1 is entire, so zeros of each L(χ) are zeros of ζ_K, and ζ_K zero-free ⇒ each L(χ) zero-free.
- Missing:
  - polynomial growth of each Hecke L(χ) (no theorem found);
  - a `Data` instance per χ;
  - an `IsGalois K L` variant, since the vendor states it over a base K, not over ℚ;
  - the link between ray characters and `Frob.mass g` (GaloisCharacterRealization and ConductorRealization exist in unified20, but the link was not checked).
- Effort: large (weeks).

### 6. Dedekind log-derivative coefficients (VERIFIED)
- `dedekindZeta_ne_zero_and_numberFieldMangoldt_hasSum` (CHECKPOINTS\…\check-4d10dd42b1\stable-ports\validation\dottie-score\dedekind-mixed-theta\DedekindRationalLogDerivative.lean:222; olean in unified20). Statement: Re s > 1 ⇒ LSeriesHasSum numberFieldMangoldt K = −ζ_K'/ζ_K.
- `residueDegreeMass_le_finrank` (:64).
- `exists_entire_dedekind_regularization` (DedekindZetaRegularization.lean:18): (w−1)Z is entire.
- Plugs in: the coefficient side of a `Data` instance for the total prime-ideal sum, if one is ever needed.

### 7. Dedekind zeta descent (VERIFIED)
- `dedekindZeta_zero_of_galois_extension` (DedekindCyclicZetaDescent.lean:11; olean in unified20). Statement: Galois L/K and Z_K(w) = 0 with Re w > 0 and w ≠ 1 ⇒ Z_L(w) = 0.
- Plugs in: with K := ℚ, a zero-free region for ζ_K gives one for ζ. That supplies `nz` for the ℚ instance of item 1.

### 8. Artin–Brauer-type cyclic product (VERIFIED)
- `exists_cyclic_fixed_field_zeta_product` (DedekindCyclicZetaProducts.lean:56). It writes ζ_K^{|G|} times products of ζ_{E_H}^{a_H}, over the cyclic subgroups H, up to finite Euler corrections.
- Plugs in: an alternative to Hecke L-functions for class-function sums, but only with integer weights. An individual g needs characters, so this does not isolate a single g. It might help a "cyclic-subgroup mean" guard. INFERRED.

### 9. Qualitative Chebotarev (VERIFIED, no error term)
- `FieldTarget.OrbitFrob.normalized / band_lower / chebotarev` (cylinder-channels\comparison\source\OrbitFrobChebotarev.lean:30, :38, :94; olean in unified20). These are Dirichlet-density lower bounds from PrimeAnalytic as s → 0⁺.
- Plugs in: they do not plug in. Theorem R needs upper bounds with an error term.

### 10. Forward and residue machinery (VERIFIED, wrong direction)
- `AxisMean.select` (work\review-fixes\project\verification\cylinder-channels\comparison\axis\source\AxisMean.lean:46). It already builds the arithmetic-mean "box" with `G := Unit, w := mean` (line ~84) before `AxisColor.pack` selects a single g.
- Other forward pieces: GreenMixForce.forced, GreenGridScale.vanish/clear, the Landau criteria (dirichlet-checked20\lib\Development\…\LandauZeroFreeCriterion.lean), and the explicit-formula files (work\lean-night\proofs\IdentityExplicit.lean, whose Hadamard `ProductLimit` is a hypothesis).
- All of these go from prime excess to zeros. None gives prime upper bounds, so a direct converse cannot be reused.

## 2. Proposed route

**Route A, the mean guard. This removes Deuring entirely. Recommended.**

1. ℚ guard (g = 1 over ℚ). Theorem R's θ premise is θ_ℚ(x) = Σ_{p≤x} log p. Get it from item 1 with K = ℚ: `nz` comes from item 7 and growth from item 3. **Available now.**
2. K guard: replace the per-g guard by a guard on the mean weight w̄ = (Σ_{g≠1} primeWeight g)/(|G|−1). For unramified p we have Σ_g mass g p = 1, so Σ_{g≠1} θ_g = θ_ℚ − θ_1 + O(ramified). Here θ_1 is d⁻¹·SplitPrefix.mass K. So θ̄(x) = x/d + O(x^t), using only items 1, 3 and 7.
3. Forward side:
   - Define a weight-generic margin guard.
   - Rerun `GreenGridScale.vanish` with `G := Unit, j := ·, w := w̄`. AxisMean.select is generic in G and w, and `Smoothed` already takes an arbitrary weight. vanish already instantiates `G := Unit` for the ℚ step.
   - The hypotheses `h0` (w̄ ≥ 0) and `h1` (w̄ ≤ log p/p) still hold.
   - The PrimeAnalytic input for w̄ is the same mean weight that vanish already consumes.
   - Effort: moderate. It is a refactor of Guard/MarginGuard and margin_clear, plus Theorem R restated for one weight. INFERRED: not yet compiled.
4. Glue:
   - Ramified primes: at most log|disc| many, O(log x).
   - Change "split" to `mass 1`: for Galois K, an unramified split p has mass 1 p = 1. For non-split p, mass 1 p = 0.
   - Prime counts to windows: Theorem R's Abel step already does this.

**Route B, per-g Chebotarev (keeps the current guard).** Use item 5 (Deuring) with a `Data` instance per Hecke character of K/K^⟨g⟩, then orthogonality.

## 3. Checked bridge (this folder)

- File: survey\SplitFromZeroFree.lean.
- Log: survey\SplitFromZeroFree.log (Lean 4.37.0, `'Survey.split_mass_of_zero_free' depends on axioms: [propext, Classical.choice, Quot.sound]`).
- Statement: `[IsGalois ℚ K] (hg : IsContinuation K g) (hβ : 1/2 ≤ β) (hb : β < 1) (nz : β < z.re → g z ≠ 0) (ht : β < t) (ht₁ : t < 1) : ∃ C ≥ 0, ∀ m ≥ 1, |SplitPrefix.mass K m - m| ≤ C * m^t`. The proof is `GreenGrid.mass_bound … (FieldPolynomial.growth hg)`.
- ProjectLib:
  - unified20\lib;
  - L37\day19\joint-project20\lib;
  - quaternion\GreenGridStrip-81c8…;
  - quaternion\GreenGridContour-8864…;
  - and the lib dirs `split-prefix-2871…`, `field-polynomial-B4A6…`, `field-growth-75A5…`, `theta-edges-6F6A…`, `gamma-edges-BA8A…`, `split-correction-B840…` and `theta-strip-013B…`, all under work\lean-night\local\quaternion.

## 4. Gaps to build

Route A:
1. **G1, weight-generic guard.** Write MarginGuard/Excess for an arbitrary weight and a mean-weight margin_clear. This is forward-side refactoring. A short Lean drop-in into existing proofs is likely.
2. **G2, partition identity.** Prove Σ_g mass g p = 1 for unramified p, plus an O(log x) bound on ramified primes. Frob.lean defines mass; this is finite algebra. The project's DedekindPrimeFiberCounting.frobenius_conjugate_count_eq_prime_degree_sum may help.
3. **G3, θ glue.** Turn `SplitPrefix.mass`, a real Finset sum up to m, into Theorem R's θ_g(x) = Σ_{p≤x} mass g p·log p, with x real and the log² form.
4. **G4, ζ_K ⇒ ζ zero-free.** Wire item 7 into `nz`, including the `IsContinuation ℚ` ↔ `IsDedekindZeta` adapters. Small.

Route B only (ground-up):
1. **G5.** Polynomial growth of Hecke L(s,χ) in strips. The analogue of FieldPolynomial over the ray-theta lattice needs a functional equation and a theta bound for ray classes. None found.
2. **G6.** Hecke character values ↔ Frob.mass g for K/K^⟨g⟩ over a non-ℚ base.
3. **G7.** A version of item 1 for a base field ≠ ℚ: the Dirichlet series is over ideals of E, regrouped by rational norm.
