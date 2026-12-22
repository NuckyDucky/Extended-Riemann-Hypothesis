import XiPersistent
import Mathlib.NumberTheory.Chebyshev
noncomputable section
namespace XiTent
open FieldTarget.CylinderThesis.TurnPulse Real Finset

private lemma oneWay (a b d : ℝ) (h : 0 ≤ d) (h1 : a-b ≤ d) (h2 : b-a ≤ d) :
    tent (1/2) a - tent (1/2) b ≤ d := by
  unfold tent
  rw [sub_le_iff_le_add]
  apply max_le (by positivity)
  have hm := le_max_right (0:ℝ) (min (b-1/2) (1-1/2*b))
  rcases le_total (b-1/2) (1-1/2*b) with he|he
  · rw [min_eq_left he] at hm ⊢
    exact (min_le_left _ _).trans (by linarith)
  · rw [min_eq_right he] at hm ⊢
    exact (min_le_right _ _).trans (by linarith)

private lemma move {x y m : ℝ} (hx : 0 < x) (hm : 0 < m) (hxy : x ≤ y) :
    |tent (1/2) (y/m) - tent (1/2) (x/m)| ≤ 2*(y-x)/x := by
  have h0 : 0 ≤ 2*(y-x)/x := by have := sub_nonneg.mpr hxy; positivity
  have ht := div_le_div_of_nonneg_right hxy hm.le
  by_cases h : x ≤ 2*m
  · have h1 : y/m-x/m ≤ 2*(y-x)/x := by
      rw [← sub_div]
      field_simp
      nlinarith [mul_le_mul_of_nonneg_right h (sub_nonneg.mpr hxy)]
    have h2 : x/m-y/m ≤ 2*(y-x)/x := by linarith
    exact abs_sub_le_iff.mpr ⟨oneWay _ _ _ h0 h1 h2,oneWay _ _ _ h0 h2 h1⟩
  · have zero (z : ℝ) (hz : x ≤ z) : tent (1/2) (z/m) = 0 := by
      have hz' : 2 ≤ z/m := (le_div_iff₀ hm).mpr (by linarith)
      exact max_eq_left ((min_le_right _ _).trans (by linarith))
    rwa [zero y hxy, zero x le_rfl, sub_self, abs_zero]

variable (K : Type) [Field K] [NumberField K]

private lemma mass_bound (y : ℝ) (hy : 0 < y) :
    ∑ m ∈ Icc 1 ⌊2*y⌋₊, XiReduced.a K 0 m ≤
      (Module.finrank ℚ K : ℝ) * (log 4 * (2*y)) := by
  have hs : Icc 1 ⌊2*y⌋₊ = Ioc 0 ⌊2*y⌋₊ := by ext; simp; omega
  rw [hs]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (Chebyshev.theta_le_log4_mul_x
    (show 0 ≤ 2*y by positivity)) (Nat.cast_nonneg _))
  rw [Chebyshev.theta, sum_filter,mul_sum]
  apply sum_le_sum
  intro m _
  by_cases hp : Nat.Prime m
  · rw [ite_eq_left hp]
    exact XiReduced.a_le K 0 m
  · simp [XiReduced.a,hp]

theorem slope : ∃ C : ℝ, 0 < C ∧ ∀ x y : ℝ, 0 < x → x ≤ y → y ≤ 2*x →
    |deficit K 0 y - deficit K 0 x| ≤ C*(y-x) := by
  let d : ℝ := Module.finrank ℚ K
  have hd : 0 ≤ d := Nat.cast_nonneg _
  have hl : 0 < log 4 := log_pos (by norm_num)
  have hc : 0 < log 2/2 := by have := log_pos (show (1:ℝ)<2 by norm_num); positivity
  refine ⟨log 2/2 + 8*d*log 4, by positivity, ?_⟩
  intro x y hx hxy hy
  have hδ := sub_nonneg.mpr hxy
  let S := Icc 1 ⌊2*y⌋₊
  let f := fun (z : ℝ) (m : ℕ) => XiReduced.a K 0 m * tent (1/2) (z/m)
  have eq : deficit K 0 x = log 2/2*x - ∑ m ∈ S, f x m := by
    unfold deficit XiVariation.P
    congr 1
    apply sum_subset
    · exact Icc_subset_Icc le_rfl (Nat.floor_mono (by linarith : 2*x ≤ 2*y))
    · intro m hm hn
      have h1 := (mem_Icc.mp hm).1
      have h2 : ⌊2*x⌋₊ < m := lt_of_not_ge (fun h => hn (mem_Icc.mpr ⟨h1,h⟩))
      have hm' : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
      have h3 : 2*x < m := lt_of_not_ge (fun h => h2.not_ge (Nat.le_floor h))
      have h4 : x/m ≤ 1/2 := (div_le_iff₀ hm').mpr (by linarith)
      unfold tent
      rw [max_eq_left ((min_le_left _ _).trans (sub_nonpos.mpr h4)), mul_zero]
  rw [eq]
  change |log 2/2*y - ∑ m ∈ S, f y m - (log 2/2*x - ∑ m ∈ S, f x m)| ≤ _
  rw [sub_sub_sub_comm, ← mul_sub, ← sum_sub_distrib, add_mul]
  refine (abs_sub _ _).trans (add_le_add (abs_of_nonneg (mul_nonneg hc.le hδ)).le ?_)
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ m ∈ S, XiReduced.a K 0 m * (2*(y-x)/x) := by
      apply sum_le_sum
      intro m hm
      have h1 := (mem_Icc.mp hm).1
      have hm' : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
      unfold f
      rw [← mul_sub,abs_mul,abs_of_nonneg (XiReduced.a_nonneg K 0 m)]
      exact mul_le_mul_of_nonneg_left (move hx hm' hxy) (XiReduced.a_nonneg K 0 m)
    _ ≤ d*(log 4*(2*y)) * (2*(y-x)/x) := by
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right (mass_bound K y (hx.trans_le hxy)) (by positivity)
    _ ≤ d*(log 4*(2*(2*x))) * (2*(y-x)/x) := by gcongr
    _ = 8*d*log 4*(y-x) := by field_simp; ring
#print axioms slope
end XiTent
