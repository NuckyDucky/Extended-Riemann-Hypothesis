import RelativeJetOrder

/-! # Selecting a relative excess from cross-multiplied jet indices

The lower and upper fields may both vanish. A mismatch between their
normalized orders at one point suffices when the real-axis orders have
the indicated orientation.
-/

namespace FieldTarget.PrimePairs.RelativeSelector

open Filter NumberField
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes

variable {K k : Type} [Field K] [NumberField K] [Field k] [NumberField k]
  {f F : ℂ → ℂ}

/-- The sign check uses only natural numbers once the first indices are known. -/
theorem real_order_iff_jets (hf : IsContinuation K f) (hF : IsContinuation k F)
    {x : ℝ} (hx : 1/2 < x) (hu : x < 1) {p q : ℕ}
    (hp : LeadingJet K x p) (hq : LeadingJet k x q) :
    (orderPerDegree k F x).re ≤ (orderPerDegree K f x).re ↔
      q * Module.finrank ℚ K ≤ p * Module.finrank ℚ k := by
  have hz : 0 < (x : ℂ).re := by rw [Complex.ofReal_re]; linarith only [hx]
  have hK : 0 < (Module.finrank ℚ K : ℝ) := by exact_mod_cast Module.finrank_pos
  have hk : 0 < (Module.finrank ℚ k : ℝ) := by exact_mod_cast Module.finrank_pos
  rw [order_of_leadingJet hF hz hu hq, order_of_leadingJet hf hz hu hp,
    ← Complex.ofReal_natCast q, ← Complex.ofReal_natCast p,
    ← Complex.ofReal_natCast (Module.finrank ℚ k), ← Complex.ofReal_natCast (Module.finrank ℚ K),
    ← Complex.ofReal_div, ← Complex.ofReal_div, Complex.ofReal_re, Complex.ofReal_re,
    div_le_div_iff₀ hk hK]
  norm_cast

variable [IsGalois ℚ K] (i : k →+* K)

theorem jet_excess (ha : FrobAnalytic K) (hf : IsContinuation K f) (hF : IsContinuation k F)
    (hreal : ∀ x : ℝ, 1/2 < x → x < 1 → ∀ p q : ℕ, LeadingJet K x p → LeadingJet k x q →
      q * Module.finrank ℚ K ≤ p * Module.finrank ℚ k)
    {z : ℂ} (hl : 1/2 < z.re) (hu : z.re < 1) {p q : ℕ}
    (hp : LeadingJet K z p) (hq : LeadingJet k z q)
    (hne : p * Module.finrank ℚ k ≠ q * Module.finrank ℚ K)
    (b : ℕ) (hb : 1 < b) :
    ∃ g : Layer i, ∃ P : ScaleParams, ∃ᶠ s in Scale.large b P, s.Excess g.val⁻¹ := by
  classical
  let := Fintype.ofFinite Gal(K/ℚ)
  let : Fintype (Layer i) := Fintype.ofFinite (Layer i)
  choose r hr using ha
  have hn := mt (layer_zero_iff_cross i hr hf hF hl hu hp hq).mp hne
  apply signal (fun g : Layer i => g.val) (r := fun g => r g.val)
    (fun g => hr _) _ hl hu _ b hb
  · intro x hx hx'
    have hx₀ : 0 < (x : ℂ).re := by rw [Complex.ofReal_re]; linarith only [hx]
    obtain ⟨m, hm⟩ := exists_leadingJet hf hx₀ hx'
    obtain ⟨n, hn'⟩ := exists_leadingJet hF hx₀ hx'
    rw [layer_difference i hr hf hF (z := (x : ℂ)) hx, Complex.sub_re]
    exact sub_nonneg.mpr ((real_order_iff_jets hf hF hx hx' hm hn').mpr
      (hreal x hx hx' m n hm hn'))
  · by_contra! hall
    exact hn (Finset.sum_eq_zero fun g _ => hall g)

end FieldTarget.PrimePairs.RelativeSelector

#print axioms FieldTarget.PrimePairs.RelativeSelector.real_order_iff_jets
#print axioms FieldTarget.PrimePairs.RelativeSelector.jet_excess
