# Port of the Hecke strip-growth files: Lean 4.35-rc3 → Lean 4.37.0 / Mathlib b19a33db

Date: 23 December 2026. The goal is stated in `GOAL.md`.

The original code comes from AxiomMath, "Dedekind Zeta Zero-Free Region",
https://github.com/AxiomMath/DedekindZetaZeroFree, commit `09afbb4ce6570c1615d58509dc197fc9f0956b7d`,
Apache 2.0. The investigators are Dean Cureton and Jesse Thorner, and AxiomProver wrote the proofs.
The local read-only copy is `~\Documents\Codex\sz-ax435\DedekindZetaZeroFree\`.
`ElementaryNormBounds.lean` is itself adapted from openai/math, commit `adc7f124…`, also Apache 2.0.
Each checked file credits these sources in its header.

## Check status

Both files were checked with `~\ERH-Local\L37\Check-SharedLean.ps1`. That ran Lean
4.37.0 (commit 8ace68f1) against the pinned shared libraries in `ERH-Local\L37\stable` (Mathlib b19a33db).
Neither check produced a `.olean`. Each check passed on its first run, so the whole port used 2 Lean calls.

| File | Imports | Log | Result |
|---|---|---|---|
| `HeckeGrowth.lean` | `Mathlib` only | `HeckeGrowth.log` | **PASS.** 0 errors. Warnings only: 4 deprecations of `Real.exp_nat_mul` and 1 unused variable. |
| `GaloisCharacterZF.lean` | `Mathlib` + 4 compiled modules from `ERH-Local\L37\day19\unified20\lib` (`-ProjectLib`) | `GaloisCharacterZF.log` | **PASS.** 0 errors, 0 warnings. |

Commands used:

```powershell
$W='~\ERH-Link\class-chebotarev-20261223\lean'
& ~\ERH-Local\L37\Check-SharedLean.ps1 -Source "$W\HeckeGrowth.lean" *> "$W\HeckeGrowth.log"
& ~\ERH-Local\L37\Check-SharedLean.ps1 -Source "$W\GaloisCharacterZF.lean" `
    -ProjectLib @('~\ERH-Local\L37\day19\unified20\lib') *> "$W\GaloisCharacterZF.log"
```

Axiom output: all 17 `#print axioms` reports are exactly `[propext, Classical.choice, Quot.sound]`. The
port has no `sorry` and adds no axioms. It assumes neither RH nor ERH and does not use the tensor obstruction.

## Source → target map

| 4.35 source (under `DedekindZetaZeroFree\`) | 4.37 target | Notes |
|---|---|---|
| `Analysis\Gamma\ElementaryNormBounds.lean` | `HeckeGrowth.lean` | Needed by the Γ strip bounds. Ported verbatim. |
| `LFunctions\Hecke\ReciprocalGammaFactorStripBounds.lean` | `HeckeGrowth.lean` | Verbatim, except one `continuity` call is now `fun_prop`. |
| `Analysis\PhragmenLindelof\QuadraticGrowthStripBounds.lean` | `HeckeGrowth.lean` | Import of `PolynomialBoundaryBounds`. One `positivity` call needed an explicit `sub_pos` fact. |
| `Analysis\PhragmenLindelof\PolynomialBoundaryBounds.lean` | `HeckeGrowth.lean` | Verbatim. |
| `LFunctions\Hecke\RegularizationStripGrowth.lean` | `HeckeGrowth.lean` | The two generic theorems are verbatim. The two Hecke-data theorems were left out (see below). |
| `LFunctions\Hecke\UniformWeakConvexity.lean` | `HeckeGrowth.lean` | Private Hecke-free lemmas made public. `heckeConductorScale F 𝔪` is now any `q ≥ 1` and `nrComplexPlaces F` is any `r`. `coherent_data_bound` and `detector_convexity_bridge` were left out (see below). |
| `LFunctions\Dedekind\ContinuationUniqueness.lean` | `GaloisCharacterZF.lean` | Verbatim. |
| `LFunctions\Dedekind\AbelianFactorizationNonvanishingAtOne.lean` | `GaloisCharacterZF.lean` | Ported the first two theorems. |
| `Nonvanishing\Descent\HolomorphicFactors.lean` | `GaloisCharacterZF.lean` | The zero-free region is now a hypothesis (see below). |
| `Nonvanishing\Hecke\GaloisCharacter.lean` | `GaloisCharacterZF.lean` | Same change: the zero-free region is a hypothesis. |

The following were reused by import and were not rebuilt. They are already compiled for 4.37 in
`unified20\lib`, from the AxiomMath vendor tree:
`Arithmetic.RayClasses.Reciprocity.ConductorRealization` (`conductorRayRealization`),
`LFunctions.Hecke.RayCharacterEntireContinuation` (`rayCharacterEntire`),
`LFunctions.Dedekind.AbelianRayCharacterFactorization` (`nontrivialCharacterFactorization`) and
`LFunctions.Dedekind.HolomorphicContinuation` (`zetaContinuation`).

Everything is in namespace `ClassChebotarev`, which avoids clashes with the `DedekindZetaZeroFree.*`
names in unified20.

## Theorems and exact statements

### `HeckeGrowth.lean` (namespace `ClassChebotarev`)

Helper lemmas without `#print axioms` lines: `gamma_norm_le_real`, `gamma_norm_le_add_nat`,
`complex_sin_norm_le_exp_im`, `gamma_real_interval_bound`, `quadratic_exp_growth_isBigO_double_exp`,
and the private `gamma_inv_reflection`. All of them compile inside the checked file.

```lean
theorem gamma_inverse_strip_exp_bound (a b : ℝ) (hab : a ≤ b) :
    ∃ G : ℝ, 0 < G ∧ ∀ s : ℂ, a ≤ s.re ∧ s.re ≤ b →
      ‖(Complex.Gamma s)⁻¹‖ ≤ G * Real.exp (Real.pi * |s.im|)

theorem gammaC_inverse_strip_exp_bound (a b : ℝ) (hab : a ≤ b) :
    ∃ GC : ℝ, 0 < GC ∧ ∀ s : ℂ, a ≤ s.re ∧ s.re ≤ b →
      ‖(Complex.Gammaℂ s)⁻¹‖ ≤ GC * Real.exp (Real.pi * |s.im|)

theorem norm_le_on_closed_strip_of_quadratic_exp_growth (a b C : ℝ)
    (hab : a < b) (f : ℂ → ℂ)
    (hhol : DiffContOnCl ℂ f {s : ℂ | a < s.re ∧ s.re < b})
    (hgrowth : ∃ M B : ℝ, 0 ≤ M ∧ 0 ≤ B ∧
      ∀ s : ℂ, a < s.re ∧ s.re < b → ‖f s‖ ≤ M * Real.exp (B * (1 + |s.im|) ^ 2))
    (hleft : ∀ s : ℂ, s.re = a → ‖f s‖ ≤ C)
    (hright : ∀ s : ℂ, s.re = b → ‖f s‖ ≤ C) :
    ∀ s : ℂ, a ≤ s.re ∧ s.re ≤ b → ‖f s‖ ≤ C

theorem norm_le_on_closed_strip_of_polynomial_boundary
    (δ : ℝ) (hδpos : 0 < δ) (hδle : δ ≤ 1 / 10)
    (k : ℕ) (H : ℝ) (hH : 0 ≤ H) (f : ℂ → ℂ)
    (hhol : DiffContOnCl ℂ f {s : ℂ | -δ < s.re ∧ s.re < 1 + δ})
    (hgrowth : ∃ M B : ℝ, 0 ≤ M ∧ 0 ≤ B ∧
      ∀ s : ℂ, -δ < s.re ∧ s.re < 1 + δ → ‖f s‖ ≤ M * Real.exp (B * (1 + |s.im|) ^ 2))
    (hboundary : ∀ s : ℂ, (s.re = -δ ∨ s.re = 1 + δ) → ‖f s‖ ≤ H * (2 + |s.im|) ^ k) :
    ∀ s : ℂ, -δ ≤ s.re ∧ s.re ≤ 1 + δ → ‖f s‖ ≤ 6 ^ k * H * (2 + |s.im|) ^ k

theorem heckeNonprincipalRegularization_quadratic_strip_growth
    (Q : ℝ) (hQ : 0 < Q) (r : ℕ) (a b : ℝ) (hab : a ≤ b) (Λ : ℂ → ℂ)
    (hΛ : ∃ C : ℝ, ∀ s : ℂ, ‖Λ s‖ ≤ C * Real.exp (‖s‖ ^ 2)) :
    ∃ M B : ℝ, 0 ≤ M ∧ 0 ≤ B ∧ ∀ (s : ℂ), a ≤ s.re → s.re ≤ b →
      ‖(Q : ℂ) ^ (-s / 2) * ((Complex.Gammaℂ s)⁻¹) ^ r * Λ s‖ ≤
        M * Real.exp (B * (1 + |s.im|) ^ 2)

theorem heckePrincipalRegularization_quadratic_strip_growth
    (Q : ℝ) (hQ : 0 < Q) (r : ℕ) (hr : 1 ≤ r) (a b : ℝ) (hab : a ≤ b) (E : ℂ → ℂ)
    (hE : ∃ C : ℝ, ∀ s : ℂ, ‖E s‖ ≤ C * Real.exp (‖s‖ ^ 2)) :
    ∃ M B : ℝ, 0 ≤ M ∧ 0 ≤ B ∧ ∀ (s : ℂ), a ≤ s.re → s.re ≤ b →
      ‖(Q : ℂ) ^ (-s / 2) * (((2 * Real.pi : ℝ) : ℂ))⁻¹ *
          (Complex.Gammaℂ (s + 1))⁻¹ * ((Complex.Gammaℂ s)⁻¹) ^ (r - 1) * E s‖ ≤
        M * Real.exp (B * (1 + |s.im|) ^ 2)

theorem order_product_growth
    (δ : ℝ) (hδ : 0 < δ) (hδle : δ ≤ 1 / 10)
    (f g : ℂ → ℂ) (A B : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hf : ∃ C : ℝ, ∀ s : ℂ, ‖f s‖ ≤ C * Real.exp (‖s‖ ^ (2 : ℝ)))
    (hg : ∀ s : ℂ, -δ ≤ s.re ∧ s.re ≤ 1 + δ → ‖g s‖ ≤ A * Real.exp (B * |s.im|)) :
    ∃ M K : ℝ, 0 ≤ M ∧ 0 ≤ K ∧ ∀ s : ℂ, -δ < s.re ∧ s.re < 1 + δ →
      ‖g s * f s‖ ≤ M * Real.exp (K * (1 + |s.im|) ^ 2)

theorem reciprocal_strip_bound (q : ℝ) (hq : 1 ≤ q) (r : ℕ) (δ : ℝ) (hδ : 0 < δ) :
    ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ ∀ s : ℂ, -δ ≤ s.re ∧ s.re ≤ 1 + δ →
      ‖(q : ℂ) ^ (-s / 2) * ((Complex.Gammaℂ s)⁻¹) ^ r‖ ≤ A * Real.exp (B * |s.im|)

theorem principal_prefactor_strip_bound (q : ℝ) (hq : 1 ≤ q) (r : ℕ) (δ : ℝ) (hδ : 0 < δ) :
    ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ ∀ s : ℂ, -δ ≤ s.re ∧ s.re ≤ 1 + δ →
      ‖(q : ℂ) ^ (-s / 2) * (((2 * Real.pi : ℝ) : ℂ))⁻¹ * (Complex.Gammaℂ (s + 1))⁻¹ *
        ((Complex.Gammaℂ s)⁻¹) ^ r‖ ≤ A * Real.exp (B * |s.im|)

theorem norm_le_detector_strip
    (δ : ℝ) (hδ : 0 < δ) (hδle : δ ≤ 1 / 10)
    (k : ℕ) (hk : 1 ≤ k) (H J : ℝ) (hH : 0 ≤ H) (hJ : 0 ≤ J)
    (f : ℂ → ℂ) (hf : Differentiable ℂ f)
    (hgr : ∃ M B : ℝ, 0 ≤ M ∧ 0 ≤ B ∧ ∀ s : ℂ, -δ < s.re ∧ s.re < 1 + δ →
      ‖f s‖ ≤ M * Real.exp (B * (1 + |s.im|) ^ 2))
    (hb : ∀ s : ℂ, (s.re = -δ ∨ s.re = 1 + δ) → ‖f s‖ ≤ H * (2 + |s.im|) ^ k)
    (hr : ∀ s : ℂ, 1 + δ ≤ s.re → s.re ≤ 4 → ‖f s‖ ≤ J * (2 + |s.im|)) :
    ∀ s : ℂ, 3 / 1000 ≤ s.re → s.re ≤ 4 → ‖f s‖ ≤ (6 ^ k * H + J) * (2 + |s.im|) ^ k
```

The following three theorems are new. They package the Hecke-free core of the 4.35 `coherent_data_bound`:

```lean
theorem detector_bound_of_prefactor
    (δ : ℝ) (hδ : 0 < δ) (hδle : δ ≤ 1 / 10)
    (g Λ : ℂ → ℂ) (A B : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hg : ∀ s : ℂ, -δ ≤ s.re ∧ s.re ≤ 1 + δ → ‖g s‖ ≤ A * Real.exp (B * |s.im|))
    (hΛ : ∃ C : ℝ, ∀ s : ℂ, ‖Λ s‖ ≤ C * Real.exp (‖s‖ ^ (2 : ℝ)))
    (hdiff : Differentiable ℂ (fun s => g s * Λ s))
    (k : ℕ) (hk : 1 ≤ k) (H J : ℝ) (hH : 0 ≤ H) (hJ : 0 ≤ J)
    (hb : ∀ s : ℂ, (s.re = -δ ∨ s.re = 1 + δ) → ‖g s * Λ s‖ ≤ H * (2 + |s.im|) ^ k)
    (hr : ∀ s : ℂ, 1 + δ ≤ s.re → s.re ≤ 4 → ‖g s * Λ s‖ ≤ J * (2 + |s.im|)) :
    ∀ s : ℂ, 3 / 1000 ≤ s.re → s.re ≤ 4 →
      ‖g s * Λ s‖ ≤ (6 ^ k * H + J) * (2 + |s.im|) ^ k

theorem nonprincipal_detector_bound   -- g = q^{-s/2} Γ_ℂ(s)^{-r}
    (δ) (hδ : 0 < δ) (hδle : δ ≤ 1/10) (q : ℝ) (hq : 1 ≤ q) (r : ℕ) (Λ : ℂ → ℂ) (hΛ : order ≤ 2 as above)
    (hdiff : Differentiable ℂ (fun s => (q : ℂ) ^ (-s / 2) * ((Complex.Gammaℂ s)⁻¹) ^ r * Λ s))
    (k) (hk : 1 ≤ k) (H J) (hH) (hJ) (hb : edge bounds) (hr : right bounds) :
    ∀ s : ℂ, 3 / 1000 ≤ s.re → s.re ≤ 4 →
      ‖(q : ℂ) ^ (-s / 2) * ((Complex.Gammaℂ s)⁻¹) ^ r * Λ s‖ ≤ (6 ^ k * H + J) * (2 + |s.im|) ^ k

theorem principal_detector_bound      -- g = q^{-s/2} (2π)^{-1} Γ_ℂ(s+1)^{-1} Γ_ℂ(s)^{-r}
    (same shape; see the file for the full binder list)
```

The file gives the full binder lists for `nonprincipal_detector_bound` and `principal_detector_bound`.
Their `hb` and `hr` are exactly the hypotheses of `detector_bound_of_prefactor`, with `g s * Λ s` written out.

### `GaloisCharacterZF.lean` (namespace `ClassChebotarev`)

```lean
def ZeroFreeFrom (L : Type) [Field L] [NumberField L] (σ₀ : ℝ) : Prop :=
  ∃ f : ℂ → ℂ, DifferentiableOn ℂ f ({1}ᶜ : Set ℂ) ∧
    (∀ s : ℂ, 1 < s.re → f s = NumberField.dedekindZeta L s) ∧
    ∀ s : ℂ, σ₀ < s.re → s ≠ 1 → f s ≠ 0

theorem continuation_unique_off_one (f g : ℂ → ℂ)
    (hf : DifferentiableOn ℂ f ({1}ᶜ : Set ℂ)) (hg : DifferentiableOn ℂ g ({1}ᶜ : Set ℂ))
    (hfg : ∀ s : ℂ, 1 < s.re → f s = g s) : Set.EqOn f g ({1}ᶜ : Set ℂ)

theorem zetaFactorization_factor_one_ne_zero
    (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L]
    {ι : Type*} [Fintype ι] (f : ι → ℂ → ℂ) (hf : ∀ i, ContinuousAt (f i) 1)
    (hfactor : ∀ s : ℂ, 1 < s.re →
      NumberField.dedekindZeta L s = (∏ i, f i s) * NumberField.dedekindZeta K s)
    (i : ι) : f i 1 ≠ 0

theorem factor_ne_zero_off_one
    (L : Type) [Field L] [NumberField L] {σ₀ : ℝ} (hZF : ZeroFreeFrom L σ₀)
    (f g : ℂ → ℂ) (hf : DifferentiableOn ℂ f ({1}ᶜ : Set ℂ))
    (hg : DifferentiableOn ℂ g ({1}ᶜ : Set ℂ))
    (hfactor : ∀ s : ℂ, 1 < s.re → f s * g s = NumberField.dedekindZeta L s)
    (s : ℂ) (hs : σ₀ < s.re) (hs1 : s ≠ 1) : f s ≠ 0

theorem galoisCharacter_ne_zero_of_zeroFree
    (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [IsAbelianGalois K L] {σ₀ : ℝ} (hZF : ZeroFreeFrom L σ₀)
    (ρ : ComplexDual (L ≃ₐ[K] L)) (hρ : ρ ≠ 1) :
    ∃ (m : Ideal (𝓞 K)) (χ : RayClassCharacter K m) (f : ℂ → ℂ),
      m ≠ ⊥ ∧ ¬ χ.IsPrincipal ∧
      (∀ (p : HeightOneSpectrum (𝓞 K)) (W : HeightOneSpectrum (𝓞 L)),
        W.asIdeal.LiesOver p.asIdeal → χ p.asIdeal = primeArtinValue ρ W) ∧
      Differentiable ℂ f ∧
      (∀ s, 1 < s.re → HasSum (fun I : Ideal (𝓞 K) =>
        χ I * (Ideal.absNorm I : ℂ) ^ (-s)) (f s)) ∧
      f 1 ≠ 0 ∧
      (∀ s, σ₀ < s.re → f s ≠ 0)
```

The original `galoisCharacter_ne_zero` fixes σ₀ = 31/32 and ends with `∀ s, 31/32 < s.re → f s ≠ 0`.
The ported version takes any σ₀ and also states `f 1 ≠ 0` without conditions.

## What was left out, and why

1. **`dedekindZeta_ne_zero` (AxiomMath `Main.lean`, the 31/32 zero-free theorem).** Its local import
   closure is about 3 845 modules and 750 000 lines. No 4.37 library holds a compiled `Main.olean`.
   I searched every `DedekindZetaZeroFree` lib folder under `ERH-Local\L37`. The port therefore
   takes the zero-free half-plane as the hypothesis `ZeroFreeFrom L σ₀`, which matches `GOAL.md`.
   With the AxiomMath theorem as input it recovers the original statement.
2. **Hecke-data theorems.** These are `nonprincipalHeckeEntireContinuation_quadratic_strip_growth` and
   `principalHeckeEntireRegularization_quadratic_strip_growth` (RegularizationStripGrowth), and
   `coherent_data_bound` and `detector_convexity_bridge` (UniformWeakConvexity). They need
   `LFunctions.Hecke.EntireRegularizations`, whose closure is 198 modules and about 25 900 lines.
   `coherent_data_bound` also needs `UniformRegularizationBoundaryBounds`: 208 modules and about
   27 200 lines, including `heckeEntireRegularizations_uniform_boundaries`. These define
   `NonprincipalRayHeckeData`, `PrincipalRayHeckeData`, `heckeConductorScale` and the edge bounds.
   None is compiled for 4.37, and rebuilding them would exceed the call budget. Their analytic content
   is ported in Hecke-free form. Instantiating the theorems needs four things: `q := heckeConductorScale F 𝔪`,
   `r := nrComplexPlaces F`, `D.order_bound 1`, and the uniform edge bounds.
   Those reduce `coherent_data_bound` to one application of `nonprincipal_detector_bound` or
   `principal_detector_bound`.
3. **Nothing failed.** Both checked files passed on their first run.

## What is verified and what is not

- **Verified (Lean 4.37, standard axioms only):** every statement listed above.
- **Not verified here:**
  - the unconditional 31/32 zero-free region;
  - the Hecke-specific instantiations and the uniform weak-convexity bridge (item 2 above);
  - any step from these growth bounds to `ClassBound K g β`. That still needs a contour shift or
    explicit formula for θ_ρ and character orthogonality. Theorem R is not touched.

## Scope: base fields with real places (not attempted)

The 4.35 strip bounds assume a totally complex base F (`hF : NumberField.IsTotallyComplex F`). That
assumption enters in two places: `one_le_nrComplexPlaces_of_totallyComplex`, and the completion factor
`q^{-s/2} Γ_ℂ(s)^{-r}`, which carries no real-place factors.

The Hecke-free theorems ported here do not assume total complexity, because `r` is arbitrary. Extending
the full chain to F with real places would take the following:

1. **Gamma factor.** Replace the completion factor by
   `q^{-s/2} ∏_{v real} Γ_ℝ(s + a_v)^{-1} Γ_ℂ(s)^{-r₂}`, where `a_v ∈ {0,1}` is the sign of χ at the
   real place v. This needs a strip bound
   `‖Γ_ℝ(s + a)⁻¹‖ ≤ G · exp(π/4 · |Im s|)` on `[a, b]`. It follows from `gamma_inverse_strip_exp_bound`
   at `(s + a)/2` together with `|π^{(s+a)/2}|`.
   `reciprocal_strip_bound` and `principal_prefactor_strip_bound` then gain a factor
   `exp((r₁ π/4) |t|)`, and `order_product_growth` absorbs it unchanged.
2. **Sign characters at real places.** A ray class character modulo 𝔪·∞_S needs the signature at the
   real places: `RayClassCharacter` would have to carry the infinite part of the modulus, as the current
   `RayClassCharacter F 𝔪` is finite-modulus only. `conductorRayRealization` would also need to return
   these signs. The Γ_ℝ shift `a_v` and the root number in the functional equation depend on them.
3. **Principal case.** With r₁ > 0 the pole-removal factor changes. The 4.35 principal regularization
   removes the pole through `Γ_ℂ(s+1)^{-1}` and uses r ≥ 1 complex places. With real places the pole at
   s = 0 comes from Γ_ℝ(s), so `principal_prefactor_strip_bound` needs a Γ_ℝ(s+2) variant, or the
   `s(s−1)` regularization.
4. **GammaEdges extension.** `revision-work\verification\cylinder-channels\comparison\source\GammaEdges.lean`
   (`gamma_reciprocal_strip`) bounds `zetaGammaReciprocal K` for all K, including real places, but only
   for the untwisted Dedekind ζ_K, where every a_v = 0. Extending it to Hecke characters means adding
   the shift a_v per real place. Its proof (Euler integral plus reflection) carries over directly.
   `FieldPolynomial.growth` already gives polynomial vertical growth of ζ_K for every K. It covers the
   identity class, but not the twisted L(s, ρ).
5. **Edge bounds.** The `UniformRegularizationBoundaryBounds` analogue (convexity on Re s = −δ from the
   functional equation) needs the real-place Gamma ratio Γ_ℝ(1−s+a)/Γ_ℝ(s+a). Its Stirling estimate is
   the real-place counterpart of the existing Γ_ℂ ratio bound.

## Files in this folder

- `GOAL.md`: the one stated goal.
- `HeckeGrowth.lean` and `HeckeGrowth.log`: the Mathlib-only growth step.
- `GaloisCharacterZF.lean` and `GaloisCharacterZF.log`: the transfer of the zero-free region to each Galois character.
- `PORT.md`: this file.
