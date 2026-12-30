import GreenAllSamples

/-! One scalar comparison for the entire family of square-root offsets.
The constant component is a single signed prime test on the actual cylinder. -/
noncomputable section
namespace GreenOffsetMean
open Finset PrimeHorn PrimeHorn.AllRanks FieldTarget GreenWaveCell GreenPrimeTest
open GreenPreviousSigns GreenReverseBudget GreenSquareSampling GreenAllSamples
open GreenSparseCylinder (grid grid_age)
open GreenSampleDrift (sample)

variable (P : PlaceChoices) (u v : ℝ)

def offset (a : ℕ) := sample P (grid (stride u) a)
def avg := (∑ a ∈ range (stride u), R u v (offset P u a)) / (stride u : ℝ)
def test (k : ℕ) :=
  (∑ a ∈ range (stride u), probe u v (offset P u a) k) / (stride u : ℝ)

theorem centered : center u v (test P u v) = 0 := by
  unfold center test
  simp only [← mul_div_assoc, mul_sum, ← sum_div]
  rw [sum_comm]
  have hc (a : ℕ) :
      (∑ k ∈ s u v, m u v k * probe u v (offset P u a) k) = 0 :=
    probe_centered u v (offset P u a)
  simp only [hc, sum_const_zero, zero_div]

theorem prime : avg P u v = response u v (test P u v) := by
  unfold avg R
  simp_rw [GreenPrimeTest.read]
  unfold test
  simp only [← mul_div_assoc, mul_sum, ← sum_div]
  rw [sum_comm]

theorem legal (hu : 0 ≤ u) (a : ℕ) : allowed u v (grid (stride u) a) := by
  refine ⟨fun _ => Nat.sub_le _ _,fun k _ => ?_⟩
  exact (Nat.cast_le.mpr (grid_age a k (positive u))).trans (stride_le hu)

theorem lower (hu : 0 ≤ u) (hv : u ≤ v) :
    2*(area P u v - 4*(u+3)) ≤ avg P u v := by
  rw [avg,le_div_iff₀ (Nat.cast_pos.mpr (positive u) : (0:ℝ) < stride u)]
  have h := sum_le_sum (s := range (stride u)) (f := fun _ => 2*(area P u v - 4*(u+3)))
    (g := fun a => R u v (offset P u a))
    (fun a _ => (GreenAllSamples.lower P hu hv (legal u v hu a)).2)
  rw [sum_const,card_range,nsmul_eq_mul,mul_comm (stride u : ℝ)] at h
  exact h

theorem upper (hu : 0 ≤ u) (hv : u ≤ v) : |avg P u v| ≤ 4*area P u v := by
  have hp : (0:ℝ) < stride u := Nat.cast_pos.mpr (positive u)
  rw [avg, abs_div, abs_of_pos hp, div_le_iff₀ hp]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have h := sum_le_sum (s := range (stride u)) (f := fun a => |R u v (offset P u a)|)
    (g := fun _ => 4*area P u v)
    (fun a _ => GreenSignEnvelope.area_bound u v (offset P u a) P hu hv)
  rw [sum_const,card_range,nsmul_eq_mul,mul_comm (stride u : ℝ)] at h
  exact h

theorem criterion : CofinalGreenRankArea P ↔ small (avg P) := by
  constructor
  · exact transfer (g := area P) (by norm_num : (0:ℝ)<4)
      (fun hu hv => (le_abs_self _).trans (upper P _ _ hu hv))
  · intro hs
    have hh : small (fun a b => avg P a b / 2) :=
      transfer (by norm_num : (0:ℝ)<1/2) (fun _ _ => by ring_nf; exact le_rfl) hs
    refine GreenSparseRead.linear_error (f := area P) ?_ hh
    intro a b ha hab
    linarith only [lower P _ _ ha hab]

theorem failure (bad : ¬ CofinalGreenRankArea P) :
    ∃ κ : ℝ, 0 < κ ∧ κ < 1/2 ∧ ∀ δ : ℝ, 0 < δ → ∃ t : ℝ, ∀ a ≥ t,
      Real.exp (κ*a) < avg P a ((1+δ)*a) := by
  rw [criterion P] at bad
  unfold small at bad
  push Not at bad
  exact bad

#print axioms centered
#print axioms prime
#print axioms legal
#print axioms lower
#print axioms upper
#print axioms criterion
#print axioms failure
end GreenOffsetMean
