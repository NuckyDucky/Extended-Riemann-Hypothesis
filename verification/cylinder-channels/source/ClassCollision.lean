import FarPressure

namespace CylinderBand
open MeasureTheory Set Real
noncomputable section

variable (S : Finset ℕ) (w : ℕ → ℝ) (a b l c : ℝ)

open Finset Filter
open scoped Classical
variable {γ : Type} [DecidableEq γ] (A : Finset γ) (label : ℕ → γ) (n : γ → ℝ)

def lane (i : γ) (p : ℕ) := if label p = i then w p / n i else 0

/-- The only class dependence in the pair term is an equality test and
the reciprocal class size. The other two terms are unclassified. -/
def collision (H : ℕ) :=
  (∑ p ∈ S, ∑ q ∈ S.filter (fun q => ¬ closePair H p q),
    if label p = label q then term w a b l p q / n (label p) else 0) +
  ((∑ i ∈ A, n i) * ((l*c)^2 * max (exp b-exp a) 0) -
    2*(l*c) * ∑ p ∈ S, w p * kernel a b l p p)

theorem lane_pair (p q : ℕ) (hp : label p ∈ A) (hn : 0 < n (label p)) :
    (∑ i ∈ A, n i * term (lane w label n i) a b l p q) =
      if label p = label q then term w a b l p q / n (label p) else 0 := by
  rw [sum_eq_single_of_mem (label p) hp]
  · by_cases he : label q = label p
    · simp only [term,lane,ite_true,he]
      field_simp
    · simp [term,lane,he,Ne.symm he]
  · intro i _ hi
    simp [term,lane,Ne.symm hi]

theorem lane_linear (p : ℕ) (hp : label p ∈ A) (hn : 0 < n (label p)) :
    (∑ i ∈ A, n i * (lane w label n i p * kernel a b l p p)) =
      w p * kernel a b l p p := by
  rw [sum_eq_single_of_mem (label p) hp]
  · simp only [lane,ite_true]
    field_simp
  · intro i _ hi
    simp [lane,Ne.symm hi]

theorem combine (H : ℕ) (hl : ∀ p ∈ S, label p ∈ A) (hn : ∀ i ∈ A, 0 < n i) :
    (∑ i ∈ A, n i * far S (lane w label n i) a b l c H) =
      collision S w a b l c A label n H := by
  simp only [far,mul_add,sum_add_distrib,collision]
  congr 1
  · simp only [mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun p hp => ?_
    rw [sum_comm]
    exact sum_congr rfl fun q _ => lane_pair w a b l A label n p q (hl p hp) (hn _ (hl p hp))
  · simp only [center,mul_sub,sum_sub_distrib, sum_mul]
    congr 1
    simp only [mul_left_comm (n _) (2*(l*c)),← mul_sum (s := A) (a := 2*(l*c))]
    congr 1
    simp only [mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun p hp => lane_linear w a b l A label n p (hl p hp) (hn _ (hl p hp))

theorem nonneg_energy : 0 ≤ energy S w a b l c :=
  integral_nonneg fun _ => mul_nonneg (exp_pos _).le (sq_nonneg _)

theorem one_le_collision (H N : ℕ) (hS : S ⊆ Finset.Icc 1 N)
    (hl : ∀ p ∈ S, label p ∈ A) (hn : ∀ i ∈ A, 1 ≤ n i)
    (hw : ∀ i ∈ A, ∀ p ∈ S, |lane w label n i p| ≤ log p / p)
    {i : γ} (hi : i ∈ A) :
    n i * energy S (lane w label n i) a b l c ≤
    collision S w a b l c A label n H + (∑ j ∈ A, n j)*shortCost H N := by
  have hp : ∀ j ∈ A, 0 < n j := fun j hj => lt_of_lt_of_le zero_lt_one (hn j hj)
  rw [← combine S w a b l c A label n H hl hp,sum_mul,← sum_add_distrib]
  refine le_trans (b := ∑ j ∈ A, n j * energy S (lane w label n j) a b l c) ?_ ?_
  · exact single_le_sum (f := fun j => n j * energy S (lane w label n j) a b l c)
      (fun j hj => mul_nonneg (hp _ hj).le (nonneg_energy ..)) hi
  · apply sum_le_sum
    intro j hj
    rw [← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (hp _ hj).le
    have h := (le_abs_self _).trans (short_bound S _ a b l c H N hS (hw j hj))
    linarith only [h]

end
end CylinderBand

#print axioms CylinderBand.lane_pair
#print axioms CylinderBand.lane_linear
#print axioms CylinderBand.combine
#print axioms CylinderBand.nonneg_energy
#print axioms CylinderBand.one_le_collision
