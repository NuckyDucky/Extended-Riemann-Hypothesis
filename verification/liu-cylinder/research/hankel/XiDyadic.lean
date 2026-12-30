import XiVariation
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

noncomputable section
namespace XiDyadic
open MeasureTheory Set FieldTarget.CylinderThesis.TurnPulse
def S (a : ℕ → ℝ) (y : ℝ) := ∑ m ∈ Finset.Icc 1 ⌊y⌋₊, a m
def Δ (a : ℕ → ℝ) (y : ℝ) := y/2 - (S a y - S a (y/2))
def cut (r : ℝ) := (Ici r).indicator (fun y : ℝ => 1/y^2)

lemma cont {X : ℝ} (hX : 0 < X) (b : ℝ) :
    ContinuousOn (fun y : ℝ => 1/y^2) (Icc X b) :=
  continuousOn_const.div (continuousOn_id.pow 2)
    (fun _ h => pow_ne_zero 2 (hX.trans_le h.1).ne')

lemma cutInt {X : ℝ} (hX : 0 < X) (r : ℝ) :
    IntegrableOn (cut r) (Icc X (2*X)) :=
  ((cont hX _).integrableOn_Icc).indicator measurableSet_Ici

lemma cutEval {X r : ℝ} (hX : 0 < X) :
    (∫ y in Icc X (2*X), cut r y) =
      if r ≤ 2*X then 1 / max X r - 1/(2*X) else 0 := by
  have e : Icc X (2*X) ∩ Ici r = Icc (max X r) (2*X) := by
    ext y
    simp only [mem_inter_iff, mem_Icc, mem_Ici, max_le_iff]
    tauto
  unfold cut
  rw [setIntegral_indicator measurableSet_Ici, e]
  split_ifs with h
  · have hp := hX.trans_le (le_max_left X r)
    have he : max X r ≤ 2*X := max_le (by linarith) h
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le he]
    have hder : ∀ x ∈ uIcc (max X r) (2*X),
        HasDerivAt (fun t : ℝ => -(t⁻¹)) (1/x^2) x := by
      rw [uIcc_of_le he]
      intro x hx
      simpa only [neg_neg, one_div, inv_pow] using! (hasDerivAt_inv (hp.trans_le hx.1).ne').neg
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder
      (ContinuousOn.intervalIntegrable (by rw [uIcc_of_le he]; exact cont hp _))]
    simp only [one_div]
    ring
  · rw [Icc_eq_empty_of_lt ((lt_of_not_ge h).trans_le (le_max_right X r)), setIntegral_empty]

lemma single {X m : ℝ} (hX : 0 < X) (hm : 0 < m) :
    X * (∫ y in Icc X (2*X), cut m y - cut (2*m) y) = tent (1/2) (X/m) := by
  rw [integral_sub (cutInt hX _) (cutInt hX _), cutEval hX, cutEval hX]
  unfold tent
  by_cases h : m ≤ X
  · have z := (le_div_iff₀ hm).mpr (show 1*m ≤ X by linarith)
    rw [ite_eq_left (show m ≤ 2*X by linarith), ite_eq_left (show 2*m ≤ 2*X by linarith),
      max_eq_left h, min_eq_right (by linarith : 1 - 1/2*(X/m) ≤ X/m-1/2)]
    by_cases h' : 2*m ≤ X
    · have t := (le_div_iff₀ hm).mpr h'
      rw [max_eq_left h', max_eq_left (by linarith : 1-1/2*(X/m) ≤ 0)]
      ring
    · have t := (div_le_iff₀ hm).mpr (le_of_not_ge h')
      rw [max_eq_right (le_of_not_ge h'), max_eq_right (by linarith : 0 ≤ 1-1/2*(X/m))]
      field_simp
      ring
  · have z := (div_le_iff₀ hm).mpr (show X ≤ 1*m by linarith)
    rw [ite_eq_right (show ¬2*m ≤ 2*X by linarith), min_eq_left (by linarith : X/m-1/2 ≤ 1-1/2*(X/m))]
    split_ifs with h'
    · have t := (le_div_iff₀ hm).mpr (show 1/2*m ≤ X by linarith)
      rw [max_eq_right (le_of_not_ge h), max_eq_right (by linarith : 0 ≤ X/m-1/2)]
      field_simp
      ring
    · have t := (div_le_iff₀ hm).mpr (show X ≤ 1/2*m by linarith)
      rw [max_eq_left (by linarith : X/m-1/2 ≤ 0)]
      ring

lemma count (a : ℕ → ℝ) {y t X : ℝ} (ht : 0 ≤ t) (hb : t ≤ 2*X)
    (r : ℕ → ℝ) (e : ∀ m : ℕ, r m ≤ y ↔ (m:ℝ) ≤ t) :
    S a t / y^2 = ∑ m ∈ Finset.Icc 1 ⌊2*X⌋₊, a m * cut (r m) y := by
  unfold S
  rw [Finset.sum_div]
  have sub : Finset.Icc 1 ⌊t⌋₊ ⊆ Finset.Icc 1 ⌊2*X⌋₊ :=
    fun _ h => Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp h).1,
      (Finset.mem_Icc.mp h).2.trans (Nat.floor_mono hb)⟩
  rw [← Finset.sum_subset sub (f := fun m => a m * cut (r m) y) (by
    intro m hm hn
    have h : y ∉ Ici (r m) := fun hy => hn (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hm).1,
      (Nat.le_floor_iff ht).mpr ((e m).mp hy)⟩)
    rw [cut, indicator_of_notMem h, mul_zero])]
  refine Finset.sum_congr rfl fun m hm => ?_
  have h : y ∈ Ici (r m) := (e m).mpr ((Nat.le_floor_iff ht).mp (Finset.mem_Icc.mp hm).2)
  rw [cut, indicator_of_mem h]
  ring

theorem identity (a : ℕ → ℝ) {X : ℝ} (hX : 0 < X) :
    XiVariation.P a X = X * ∫ y in X..2*X, Δ a y / y^2 := by
  let I := Icc X (2*X)
  let D := Finset.Icc 1 ⌊2*X⌋₊
  let f := fun (m : ℕ) (y : ℝ) => a m * (cut m y - cut (2*m) y)
  have hi : ∀ m ∈ D, IntegrableOn (f m) I := fun m _ =>
    ((cutInt hX _).sub (cutInt hX _)).const_mul _
  have h0 : IntegrableOn (fun y : ℝ => 1/2 * y⁻¹) I :=
    (continuousOn_const.mul (continuousOn_id.inv₀ (fun y (hy : y ∈ Icc X (2*X)) => (hX.trans_le hy.1).ne'))).integrableOn_Icc
  have h : Set.EqOn (fun y => Δ a y / y^2)
      (fun y : ℝ => 1/2*y⁻¹ - ∑ m ∈ D, f m y) I := by
    intro y hy
    have hy0 := hX.trans_le hy.1
    have hy2 : y ≤ 2*X := hy.2
    dsimp [Δ,D,f]
    rw [sub_div, sub_div, count a hy0.le hy2 (fun m => m) (fun m => Iff.rfl),
      count a (show 0 ≤ y/2 by linarith) (show y/2 ≤ 2*X by linarith)
        (fun m => 2*m) (fun m => by constructor <;> intro <;> linarith)]
    simp_rw [mul_sub, Finset.sum_sub_distrib]
    congr 1
    field_simp
  have le : X ≤ 2*X := by linarith
  rw [intervalIntegral.integral_of_le le, ← integral_Icc_eq_integral_Ioc,
    setIntegral_congr_fun measurableSet_Icc h, integral_sub h0 (integrable_finsetSum D hi),
    integral_finsetSum D hi, integral_const_mul, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le le, integral_inv_of_pos hX (by positivity),
    mul_div_cancel_right₀ _ hX.ne', mul_sub, Finset.mul_sum]
  unfold XiVariation.P
  congr 1
  · ring
  refine Finset.sum_congr rfl fun m hm => ?_
  have hm0 : 0 < m := (Finset.mem_Icc.mp hm).1
  unfold f
  rw [integral_const_mul, mul_left_comm X, single hX (by exact_mod_cast hm0)]

#print axioms identity
end XiDyadic
