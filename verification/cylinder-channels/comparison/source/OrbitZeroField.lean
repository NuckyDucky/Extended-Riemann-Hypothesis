import OrbitZero
import OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale

/-!
# The regular dilation band at exponent zero

At m = 1 the cardinality bounds force the band to have no intervals.
The fundamental band and its buffered core still exist.
-/
namespace FieldTarget.OrbitZero
open Real Filter
open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes

/-- The upper cardinality bound vanishes for every c when m = 1. -/
theorem empty_of_regular {b : ℕ} {c : ℝ} {H : Band} (h : RegularH b 1 c H) :
    H.carrier = ∅ := by
  have hzero : H.intervals.card = 0 := by simpa [Band.card] using h.card_le
  simp [Band.carrier, Finset.card_eq_zero.mp hzero]

/-- At exponent zero, excess over a regular dilation band holds for every weight. -/
theorem degenerate {q : ℕ} (hq : 2 ≤ q) (c : ℝ) (hc : 0 < c) :
    ∀ᶠ b : ℕ in atTop, ∃ L core H, RegularL b 1 q L core ∧ RegularH b 1 c H ∧
      H.carrier = ∅ ∧ ∀ d w, BandExcess b 1 q H core d w := by
  let H : Band := ⟨∅, by simp, by simp, by simp⟩
  filter_upwards [eventually_ge_atTop (8 * q)] with b hb
  obtain ⟨L,core,hL⟩ := regular hq (b := b) (by exact_mod_cast hb)
  have hH : RegularH b 1 c H := by
    refine ⟨by simp [H, Band.carrier], by simp [H, Band.card], ?_, by simp [H]⟩
    rw [show H.card = 0 from rfl, Nat.cast_zero]
    exact mul_nonneg (inv_nonneg.mpr hc.le) (log_nonneg (by simp))
  have he := empty_of_regular hH
  refine ⟨L,core,H,hL,hH,he,?_⟩
  simp [BandExcess, he]

end FieldTarget.OrbitZero

#print axioms FieldTarget.OrbitZero.empty_of_regular
#print axioms FieldTarget.OrbitZero.degenerate
