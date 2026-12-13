import RelativeDisk

/-! # The relative layer from first nonzero Taylor coefficients

At the same complex input in the strip, compare the two first nonzero
jet indices after cross-multiplication by the field degrees. This also
applies when both fields vanish and neither is known to be clear.
-/

namespace FieldTarget.PrimePairs.RelativeSelector

open Complex Filter NumberField Metric Set
open FieldTarget.FixedDottieMesh
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
open scoped Topology

variable {K k : Type} [Field K] [NumberField K] [Field k] [NumberField k]

def LeadingJet (L : Type) [Field L] [NumberField L] (z : ℂ) (n : ℕ) : Prop :=
  (∀ j < n, DiskMatrix.jet (mixedThetaCompletedReading L) z j = 0) ∧
    DiskMatrix.jet (mixedThetaCompletedReading L) z n ≠ 0

private theorem jet_zero_iff (f : ℂ → ℂ) (z : ℂ) (j : ℕ) :
    DiskMatrix.jet f z j = 0 ↔ iteratedDeriv j f z = 0 := by
  have h : (j.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero j
  rw [DiskMatrix.jet, div_eq_zero_iff, or_iff_left h]

theorem completed_order_eq {F : ℂ → ℂ} (hF : IsContinuation k F)
    {z : ℂ} (hl : 0 < z.re) (hu : z.re < 1) :
    analyticOrderAt (mixedThetaCompletedReading k) z = analyticOrderAt (meromorphicZeta F) z := by
  have h₀ : z ≠ 0 := by rintro rfl; norm_num at hl
  have h₁ : z ≠ 1 := by rintro rfl; norm_num at hu
  have hs := (mixedThetaSignedReading_differentiableOn k).analyticOnNhd
    (continuous_re.isOpen_preimage _ isOpen_Ioo) z ⟨hl, hu⟩
  let P : ℂ → ℂ := fun w => w * (1-w)
  have hP : AnalyticAt ℂ P z := analyticAt_id.mul (analyticAt_const.sub analyticAt_id)
  have hp : P z ≠ 0 := mul_ne_zero h₀ (sub_ne_zero.mpr h₁.symm)
  have hI : AnalyticAt ℂ P⁻¹ z := hP.inv hp
  have hI₀ : (P⁻¹) z ≠ 0 := inv_ne_zero hp
  have he : mixedThetaCompletedReading k = mixedThetaSignedReading k * P⁻¹ := by
    funext w
    exact div_eq_mul_inv _ _
  have hz : mixedThetaContinuation k =ᶠ[𝓝 z] meromorphicZeta F := by
    filter_upwards [eventually_ne_nhds h₁] with w hw
    exact continuation_eq_off_one (mixedThetaContinuation_isDedekind k) (continuation_dedekind hF) hw
  rw [he, analyticOrderAt_mul hs hI, hI.analyticOrderAt_eq_zero.mpr hI₀, add_zero,
    mixedThetaSignedReading_order_eq_continuation k hl hu, analyticOrderAt_congr hz]

theorem leadingJet_iff {F : ℂ → ℂ} (hF : IsContinuation k F) {z : ℂ}
    (hl : 0 < z.re) (hu : z.re < 1) (n : ℕ) :
    LeadingJet k z n ↔ analyticOrderAt (meromorphicZeta F) z = n := by
  have h := (mixedThetaCompletedReading_differentiableOn k).analyticOnNhd
    (continuous_re.isOpen_preimage _ isOpen_Ioo) z ⟨hl, hu⟩
  rw [← completed_order_eq hF hl hu, analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero h]
  simp only [LeadingJet, jet_zero_iff, ne_eq]

theorem exists_leadingJet {F : ℂ → ℂ} (hF : IsContinuation k F) {z : ℂ}
    (hl : 0 < z.re) (hu : z.re < 1) : ∃ n : ℕ, LeadingJet k z n := by
  have h₁ : z ≠ 1 := by rintro rfl; norm_num at hu
  have hne : analyticOrderAt (meromorphicZeta F) z ≠ ⊤ := by
    intro ht
    apply hF.order_ne_top z
    rw [(hF.analyticAt h₁).meromorphicOrderAt_eq, ht, ENat.map_top]
  exact ⟨_, (leadingJet_iff hF hl hu _).mpr (Nat.cast_analyticOrderNatAt hne).symm⟩

theorem order_of_leadingJet {F : ℂ → ℂ} (hF : IsContinuation k F) {z : ℂ}
    (hl : 0 < z.re) (hu : z.re < 1) {n : ℕ} (hn : LeadingJet k z n) :
    orderPerDegree k F z = (n : ℂ) / (Module.finrank ℚ k : ℂ) := by
  have h₁ : z ≠ 1 := by rintro rfl; norm_num at hu
  rw [orderPerDegree, (hF.analyticAt h₁).meromorphicOrderAt_eq,
    (leadingJet_iff hF hl hu n).mp hn, ENat.map_natCast, WithTop.untop₀_coe, Int.cast_natCast]

variable [IsGalois ℚ K] (i : k →+* K)
  [Fintype Gal(K/ℚ)] [Fintype (Layer i)]
  {r : Gal(K/ℚ) → ℂ → ℂ}
  (hr : ∀ g, PrimeAnalytic (primeWeight g) (r g) (Module.finrank ℚ K))
  {f F : ℂ → ℂ} (hf : IsContinuation K f) (hF : IsContinuation k F)
  {z : ℂ} (hl : 1/2 < z.re) (hu : z.re < 1)
include hr hf hF hl hu

theorem layer_from_jets {p q : ℕ} (hp : LeadingJet K z p) (hq : LeadingJet k z q) :
    (∑ g : Layer i, r g.val z) =
      (p : ℂ) / (Module.finrank ℚ K : ℂ) - (q : ℂ) / (Module.finrank ℚ k : ℂ) := by
  have hz : 0 < z.re := by linarith only [hl]
  rw [layer_difference i hr hf hF hl, order_of_leadingJet hf hz hu hp,
    order_of_leadingJet hF hz hu hq]

theorem layer_zero_iff_cross {p q : ℕ} (hp : LeadingJet K z p) (hq : LeadingJet k z q) :
    (∑ g : Layer i, r g.val z) = 0 ↔
      p * Module.finrank ℚ k = q * Module.finrank ℚ K := by
  have hd : (Module.finrank ℚ K : ℂ) ≠ 0 := by exact_mod_cast Module.finrank_pos.ne'
  have he : (Module.finrank ℚ k : ℂ) ≠ 0 := by exact_mod_cast Module.finrank_pos.ne'
  rw [layer_from_jets i hr hf hF hl hu hp hq, sub_eq_zero, div_eq_div_iff hd he]
  norm_cast

theorem layer_detected_iff_jets :
    (∑ g : Layer i, r g.val z) ≠ 0 ↔
      ∃ p q : ℕ, LeadingJet K z p ∧ LeadingJet k z q ∧
        p * Module.finrank ℚ k ≠ q * Module.finrank ℚ K := by
  constructor
  · intro h
    have hz : 0 < z.re := by linarith only [hl]
    obtain ⟨p, hp⟩ := exists_leadingJet hf hz hu
    obtain ⟨q, hq⟩ := exists_leadingJet hF hz hu
    exact ⟨p, q, hp, hq, mt (layer_zero_iff_cross i hr hf hF hl hu hp hq).mpr h⟩
  · rintro ⟨_, _, hp, hq, h⟩
    exact mt (layer_zero_iff_cross i hr hf hF hl hu hp hq).mp h

end FieldTarget.PrimePairs.RelativeSelector

#print axioms FieldTarget.PrimePairs.RelativeSelector.completed_order_eq
#print axioms FieldTarget.PrimePairs.RelativeSelector.leadingJet_iff
#print axioms FieldTarget.PrimePairs.RelativeSelector.exists_leadingJet
#print axioms FieldTarget.PrimePairs.RelativeSelector.order_of_leadingJet
#print axioms FieldTarget.PrimePairs.RelativeSelector.layer_from_jets
#print axioms FieldTarget.PrimePairs.RelativeSelector.layer_zero_iff_cross
#print axioms FieldTarget.PrimePairs.RelativeSelector.layer_detected_iff_jets
