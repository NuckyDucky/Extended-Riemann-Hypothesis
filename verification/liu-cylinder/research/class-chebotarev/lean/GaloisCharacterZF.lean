import Mathlib
import DedekindZetaZeroFree.Arithmetic.RayClasses.Reciprocity.ConductorRealization
import DedekindZetaZeroFree.LFunctions.Hecke.RayCharacterEntireContinuation
import DedekindZetaZeroFree.LFunctions.Dedekind.AbelianRayCharacterFactorization
import DedekindZetaZeroFree.LFunctions.Dedekind.HolomorphicContinuation

/-!
# Galois-character L-functions inherit a zero-free half-plane from ζ_L

Private research file, 23 December 2026 (class-chebotarev-20261223).
Checked against the compiled 4.37 library `ERH-Local\L37\day19\unified20\lib`.

## Credit

Port of Lean 4.35-rc3 code from the AxiomMath formalization "Dedekind Zeta
Zero-Free Region" (https://github.com/AxiomMath/DedekindZetaZeroFree, commit
`09afbb4ce6570c1615d58509dc197fc9f0956b7d`, Apache License 2.0).
Investigators: Dean Cureton and Jesse Thorner; proofs and Lean formalization
by AxiomProver at Axiom Math. Local read-only copy:
`~\Documents\Codex\sz-ax435\DedekindZetaZeroFree\`. Sources:

* `LFunctions/Dedekind/ContinuationUniqueness.lean`
* `LFunctions/Dedekind/AbelianFactorizationNonvanishingAtOne.lean`
  (`zetaFactorization_product_at_one`, `zetaFactorization_factor_one_ne_zero`)
* `Nonvanishing/Descent/HolomorphicFactors.lean` (`factor_ne_zero_off_one`)
* `Nonvanishing/Hecke/GaloisCharacter.lean` (`galoisCharacter_ne_zero`)

## Change of statement

The 4.35 originals call `DedekindZetaZeroFree.dedekindZeta_ne_zero`
(`Main.lean`, the unconditional 31/32 zero-free theorem). Its import closure is
about 3 800 modules and is not compiled for 4.37. Here the zero-free
half-plane for ζ_L is an explicit hypothesis `ZeroFreeFrom L σ₀`, for any
`σ₀`. With `σ₀ = 31/32` and the AxiomMath theorem as input, the statements
coincide with the originals. No RH or ERH is assumed.
-/

namespace ClassChebotarev

open scoped NumberField Topology
open Filter
open DedekindZetaZeroFree DedekindZetaZeroFree.AbelianQuotient IsDedekindDomain

/-- ζ_L has a continuation to `ℂ ∖ {1}` with no zero on `Re s > σ₀`, `s ≠ 1`. -/
def ZeroFreeFrom (L : Type) [Field L] [NumberField L] (σ₀ : ℝ) : Prop :=
  ∃ f : ℂ → ℂ, DifferentiableOn ℂ f ({1}ᶜ : Set ℂ) ∧
    (∀ s : ℂ, 1 < s.re → f s = NumberField.dedekindZeta L s) ∧
    ∀ s : ℂ, σ₀ < s.re → s ≠ 1 → f s ≠ 0

/-! ## Continuation uniqueness (`ContinuationUniqueness.lean`) -/

theorem holomorphic_eqOn_of_open_agreement
    (U V : Set ℂ) (f g : ℂ → ℂ)
    (hU : IsOpen U) (hUc : IsPreconnected U)
    (hV : IsOpen V) (hVne : V.Nonempty) (hVU : V ⊆ U)
    (hf : DifferentiableOn ℂ f U) (hg : DifferentiableOn ℂ g U)
    (hfg : Set.EqOn f g V) : Set.EqOn f g U := by
  obtain ⟨z₀, hz₀⟩ := hVne
  have hf' : AnalyticOnNhd ℂ f U := (Complex.analyticOnNhd_iff_differentiableOn hU).mpr hf
  have hg' : AnalyticOnNhd ℂ g U := (Complex.analyticOnNhd_iff_differentiableOn hU).mpr hg
  have hnhds : f =ᶠ[nhds z₀] g :=
    Filter.eventuallyEq_iff_exists_mem.mpr ⟨V, hV.mem_nhds hz₀, hfg⟩
  exact fun z hz => hf'.eqOn_of_preconnected_of_eventuallyEq hg' hUc (hVU hz₀) hnhds hz

theorem puncturedPlane_isPreconnected (a : ℂ) :
    IsPreconnected ({a}ᶜ : Set ℂ) := by
  have hrank : (1 : Cardinal) < Module.rank ℝ ℂ := by
    rw [Complex.rank_real_complex]; norm_num
  exact (isConnected_compl_singleton_of_one_lt_rank hrank a).isPreconnected

theorem continuation_unique_off_one
    (f g : ℂ → ℂ)
    (hf : DifferentiableOn ℂ f ({1}ᶜ : Set ℂ))
    (hg : DifferentiableOn ℂ g ({1}ᶜ : Set ℂ))
    (hfg : ∀ s : ℂ, 1 < s.re → f s = g s) :
    Set.EqOn f g ({1}ᶜ : Set ℂ) := by
  refine holomorphic_eqOn_of_open_agreement ({1}ᶜ) {s : ℂ | 1 < s.re} f g
    isOpen_compl_singleton ?_ (isOpen_lt continuous_const Complex.continuous_re)
    ⟨2, by norm_num⟩ ?_ hf hg ?_
  · exact puncturedPlane_isPreconnected 1
  · intro s hs hs1
    rw [hs1] at hs
    norm_num at hs
  · intro s hs
    exact hfg s hs

/-! ## Non-vanishing at `s = 1` (`AbelianFactorizationNonvanishingAtOne.lean`) -/

theorem zetaFactorization_product_at_one
    (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L]
    {ι : Type*} [Fintype ι] (f : ι → ℂ → ℂ)
    (hf : ∀ i, ContinuousAt (f i) 1)
    (hfactor : ∀ s : ℂ, 1 < s.re →
      NumberField.dedekindZeta L s =
        (∏ i, f i s) * NumberField.dedekindZeta K s) :
    (NumberField.dedekindZeta_residue L : ℂ) =
      (∏ i, f i 1) * (NumberField.dedekindZeta_residue K : ℂ) := by
  have hp : Tendsto (fun x : ℝ => ∏ i, f i (x : ℂ)) (𝓝[>] 1)
      (𝓝 (∏ i, f i 1)) := by
    apply tendsto_finsetProd
    intro i _
    exact (hf i).tendsto.comp
      (Complex.continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  have hlim := hp.mul (NumberField.tendsto_sub_one_mul_dedekindZeta_nhdsGT K)
  apply tendsto_nhds_unique (NumberField.tendsto_sub_one_mul_dedekindZeta_nhdsGT L)
  apply hlim.congr'
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hx' : 1 < (x : ℂ).re := hx
  rw [hfactor (x : ℂ) hx']
  ring

theorem zetaFactorization_factor_one_ne_zero
    (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L]
    {ι : Type*} [Fintype ι] (f : ι → ℂ → ℂ)
    (hf : ∀ i, ContinuousAt (f i) 1)
    (hfactor : ∀ s : ℂ, 1 < s.re →
      NumberField.dedekindZeta L s =
        (∏ i, f i s) * NumberField.dedekindZeta K s)
    (i : ι) : f i 1 ≠ 0 := by
  have hres : (NumberField.dedekindZeta_residue L : ℂ) ≠ 0 := by
    exact_mod_cast NumberField.dedekindZeta_residue_ne_zero L
  rw [zetaFactorization_product_at_one K L f hf hfactor] at hres
  exact (Finset.prod_ne_zero_iff.mp (mul_ne_zero_iff.mp hres).1) i (Finset.mem_univ i)

/-! ## Factors of ζ_L (`HolomorphicFactors.lean`, zero-free region as hypothesis) -/

theorem factor_ne_zero_off_one
    (L : Type) [Field L] [NumberField L] {σ₀ : ℝ} (hZF : ZeroFreeFrom L σ₀)
    (f g : ℂ → ℂ)
    (hf : DifferentiableOn ℂ f ({1}ᶜ : Set ℂ))
    (hg : DifferentiableOn ℂ g ({1}ᶜ : Set ℂ))
    (hfactor : ∀ s : ℂ, 1 < s.re → f s * g s = NumberField.dedekindZeta L s)
    (s : ℂ) (hs : σ₀ < s.re) (hs1 : s ≠ 1) : f s ≠ 0 := by
  obtain ⟨z, hz, hzeq, hzne⟩ := hZF
  have heq : Set.EqOn (fun t => f t * g t) z ({1}ᶜ : Set ℂ) :=
    continuation_unique_off_one _ _ (hf.mul hg) hz
      (fun t ht => (hfactor t ht).trans (hzeq t ht).symm)
  intro hzero
  have hprod := heq (show s ∈ ({1}ᶜ : Set ℂ) from hs1)
  change f s * g s = z s at hprod
  rw [hzero, zero_mul] at hprod
  exact hzne s hs hs1 hprod.symm

/-! ## Galois characters (`GaloisCharacter.lean`) -/

private instance galoisCharacterCommGroup (K L : Type) [Field K] [Field L] [Algebra K L]
    [IsAbelianGalois K L] : CommGroup (L ≃ₐ[K] L) :=
  { (inferInstance : Group (L ≃ₐ[K] L)) with mul_comm := fun σ τ => mul_comm' σ τ }

/-- `galoisCharacter_ne_zero` with the zero-free half-plane `Re s > σ₀` of ζ_L
as a hypothesis (the original uses σ₀ = 31/32 from `Main.lean`). -/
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
      (∀ s, σ₀ < s.re → f s ≠ 0) := by
  obtain ⟨m, χ, hm, hm1, hχ1, hnonprincipal, hprime⟩ := conductorRayRealization K L
  let D := ComplexDual (L ≃ₐ[K] L)
  let E := {σ : D // σ ≠ 1}
  choose F hF hsum using fun σ : E =>
    rayCharacterEntire K (m σ.1) (hm σ.1) (χ σ.1) (hnonprincipal σ.1 σ.2)
  have hfactor (s : ℂ) (hs : 1 < s.re) :
      NumberField.dedekindZeta L s = (∏ σ : E, F σ s) * NumberField.dedekindZeta K s := by
    rw [nontrivialCharacterFactorization K L m χ hm hprime hχ1 s hs]
    congr 1
    exact Finset.prod_congr rfl fun σ _ => (hsum σ s hs).tsum_eq
  let r : E := ⟨ρ, hρ⟩
  have hone : F r 1 ≠ 0 := zetaFactorization_factor_one_ne_zero K L F
    (fun σ => (hF σ).continuous.continuousAt) hfactor r
  refine ⟨m ρ, χ ρ, F r, hm ρ, hnonprincipal ρ hρ, hprime ρ, hF r, hsum r, hone, ?_⟩
  intro s hs
  by_cases hs1 : s = 1
  · subst s
    exact hone
  obtain ⟨z, hz, hzeq⟩ := zetaContinuation K
  let g : ℂ → ℂ := fun t => (∏ σ ∈ Finset.univ.erase r, F σ t) * z t
  have hprodDiff : Differentiable ℂ (fun t => ∏ σ ∈ Finset.univ.erase r, F σ t) := by
    apply Differentiable.fun_finsetProd
    intro σ _
    exact hF σ
  have hg : DifferentiableOn ℂ g ({1}ᶜ : Set ℂ) :=
    hprodDiff.differentiableOn.mul hz
  apply factor_ne_zero_off_one L hZF (F r) g (hF r).differentiableOn hg _ s hs hs1
  intro t ht
  dsimp [g]
  rw [hzeq t ht, hfactor t ht]
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ r)]
  ring

end ClassChebotarev

#print axioms ClassChebotarev.continuation_unique_off_one
#print axioms ClassChebotarev.zetaFactorization_factor_one_ne_zero
#print axioms ClassChebotarev.factor_ne_zero_off_one
#print axioms ClassChebotarev.galoisCharacter_ne_zero_of_zeroFree
