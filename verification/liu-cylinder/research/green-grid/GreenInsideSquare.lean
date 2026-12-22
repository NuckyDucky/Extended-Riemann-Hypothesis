import GreenInsideChoice
import GreenSignedError

noncomputable section
namespace GreenInsideSquare
open Finset PrimeHorn PrimeHorn.AllRanks GreenInsideClasses GreenInsideMean
open GreenReverseBudget GreenInsideOut

variable (P : PlaceChoices)

def Q (d u v : ℝ) : Quaternion ℝ := ⟨√(I P d u v), √(C P d u v), 0, 0⟩

theorem masses {d : ℝ} (hd : d = 1 ∨ d = -1) (u v : ℝ) :
    0 ≤ I P d u v ∧ 0 ≤ C P d u v := by
  constructor
  · unfold I
    refine div_nonneg (sum_nonneg fun p _ => mul_nonneg ?_ (weight_nonneg P hd u v p)) (by norm_num)
    unfold GreenTraffic.green
    split
    · exact mul_nonneg (by norm_num) (Real.log_natCast_nonneg _)
    · exact le_rfl
  · unfold C
    refine div_nonneg (sum_nonneg fun p _ => mul_nonneg ?_ (weight_nonneg P hd u v p)) (by norm_num)
    unfold GreenTraffic.turn
    split
    · exact Real.log_natCast_nonneg _
    · exact le_rfl

theorem square {d : ℝ} (hd : d = 1 ∨ d = -1) (u v : ℝ) :
    (Q P d u v ^ 2).re = I P d u v - C P d u v := by
  obtain ⟨hi,hc⟩ := masses P hd u v
  rw [pow_two, Quaternion.re_mul]
  simp only [Q, ← sq, Real.sq_sqrt hi, Real.sq_sqrt hc]
  ring

theorem factor {d : ℝ} (hd : d = 1 ∨ d = -1) (u v : ℝ) :
    (Q P d u v ^ 2).re =
      (√(I P d u v) - √(C P d u v)) * (√(I P d u v) + √(C P d u v)) := by
  obtain ⟨hi,hc⟩ := masses P hd u v
  rw [square P hd]
  linear_combination -Real.sq_sqrt hi + Real.sq_sqrt hc

theorem normSq {d : ℝ} (hd : d = 1 ∨ d = -1) (u v : ℝ) :
    Quaternion.normSq (Q P d u v) = I P d u v + C P d u v := by
  obtain ⟨hi,hc⟩ := masses P hd u v
  rw [Quaternion.normSq_def']
  simp only [Q]
  linear_combination Real.sq_sqrt hi + Real.sq_sqrt hc

def L (u v : ℝ) := min (2 * |I P 1 u v - C P 1 u v|)
  (2 * |C P (-1) u v - I P (-1) u v|)

theorem read (u v : ℝ) :
    L P u v = min (2 * |(Q P 1 u v ^ 2).re|) (2 * |(Q P (-1) u v ^ 2).re|) := by
  rw [square P (Or.inl rfl), square P (Or.inr rfl), L, abs_sub_comm (C P (-1) u v)]

theorem sandwich (u v : ℝ) : bill P u v ≤ L P u v ∧ L P u v ≤ |bill P u v| := by
  have he : L P u v = min |value P 1 u v| |value P (-1) u v| := by
    rw [L, (contrasts P u v).1, (contrasts P u v).2, abs_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ)<2)]
  rw [he,bill]
  refine ⟨min_le_min (le_abs_self _) (le_abs_self _), ?_⟩
  rcases le_total (value P 1 u v) (value P (-1) u v) with h|h
  · rw [min_eq_left h]
    exact min_le_left _ _
  · rw [min_eq_right h]
    exact min_le_right _ _

theorem error {u v : ℝ} (hu : 0 ≤ u) (hv : u ≤ v) :
    |L P u v - area P u v| ≤ loss P u v ∧ loss P u v ≤ 18 * Real.log 4 := by
  obtain ⟨hl,hr⟩ := sandwich P u v
  rw [exact_bill P hu hv] at hl hr
  obtain ⟨hp,hc⟩ := bounded_loss P hu hv
  have ha : 0 ≤ area P u v := by
    rw [GreenWindowTensor.read_area P hu hv]
    exact div_nonneg (sub_nonneg.mpr (GreenBalanceTransfer.abs_net u v)) (by norm_num)
  have ht : |area P u v - loss P u v| ≤ area P u v + loss P u v :=
    abs_le.mpr ⟨by linarith, by linarith⟩
  exact ⟨abs_le.mpr ⟨by linarith only [hl], by linarith only [hr,ht]⟩,hc⟩

theorem criterion : CofinalGreenRankArea P ↔ small (L P) := by
  constructor
  · apply GreenSparseCylinder.additive (g := area P) (C := allowance)
    intro u v hu hv
    obtain ⟨h,hc⟩ := error P hu hv
    exact sub_le_iff_le_add'.mp ((le_abs_self _).trans (h.trans hc))
  · apply GreenSparseCylinder.additive (f := area P) (C := allowance)
    intro u v hu hv
    obtain ⟨h,hc⟩ := error P hu hv
    rw [abs_sub_comm] at h
    exact sub_le_iff_le_add'.mp ((le_abs_self _).trans (h.trans hc))

/-- Abstract masses only. Both subtotals meet their references and the
unmasked class totals agree, yet both directional gains equal 6t. -/
theorem example_masses (t : ℝ) (ht : 0 < t) :
    ∃ i c j d : ℝ, 0 ≤ i ∧ 0 ≤ c ∧ 0 ≤ j ∧ 0 ≤ d ∧
      i + 2*c = 3*t ∧ j + 2*d = 3*(2*t) ∧ i+j = c+d ∧
      min (2*(i-c)) (2*(d-j)) = 6*t := by
  refine ⟨3*t,0,0,3*t,by positivity,le_rfl,le_rfl,by positivity,?_⟩
  simp only [mul_zero, add_zero, zero_add, sub_zero, min_self]
  exact ⟨trivial, by ring, trivial, by ring⟩

def marked (d u v : ℝ) (n : ℕ) := GreenSignedError.layer (Q P d u v ^ 2).re n

theorem signed_read {d : ℝ} (hd : d = 1 ∨ d = -1) (u v : ℝ) (n : ℕ) :
    GreenSignedError.radius (marked P d u v n) = |I P d u v - C P d u v| ∧
    GreenSignedError.signed (marked P d u v n) = I P d u v - C P d u v := by
  rw [marked, square P hd, GreenSignedError.read_radius, GreenSignedError.read_signed]
  exact ⟨rfl,rfl⟩

#print axioms signed_read
#print axioms masses
#print axioms square
#print axioms factor
#print axioms normSq
#print axioms read
#print axioms sandwich
#print axioms error
#print axioms criterion
#print axioms example_masses
end GreenInsideSquare
