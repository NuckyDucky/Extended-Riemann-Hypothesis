import XiPersistent

/-! Signed quadrature on the Green progression. All samples use
the same integer stride, including the upper part of each tent. -/
noncomputable section
namespace XiTent
open XiDyadic MeasureTheory Set Real
set_option maxHeartbeats 1100000

theorem delta_int (a : ℕ → ℝ) {X : ℝ} (hX : 0 < X) :
    IntegrableOn (fun y => Δ a y / y^2) (Icc X (2*X)) := by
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
  exact (h0.sub (integrable_finsetSum D hi)).congr_fun h.symm measurableSet_Icc

def stencil (n k : ℕ) (F : ℕ → ℝ) : ℝ :=
  ((n:ℝ)*k) * ∑ j ∈ Finset.Ico k (2*k),
    F j * (1/((n:ℝ)*j) - 1/((n:ℝ)*↑(j+1:ℕ)))

theorem rectangle {x y : ℝ} (hx : 0 < x) (hy : x ≤ y) (b : ℝ) :
    (∫ u in x..y, b/u^2) = b * (1/x - 1/y) := by
  have hd : ∀ z ∈ uIcc x y, HasDerivAt (fun t : ℝ => -(t⁻¹)) (1/z^2) z := by
    rw [uIcc_of_le hy]
    intro z hz
    simpa only [neg_neg, one_div, inv_pow] using! (hasDerivAt_inv (hx.trans_le hz.1).ne').neg
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (ContinuousOn.intervalIntegrable (by rw [uIcc_of_le hy]; exact XiDyadic.cont hx _))
  rw [show (fun u : ℝ => b/u^2) = (fun u : ℝ => b*(1/u^2)) by funext; ring,
    intervalIntegral.integral_const_mul,h]
  simp only [one_div]
  ring

theorem quadrature (a : ℕ → ℝ) {n k : ℕ} (hn : 0 < n) (hk : 0 < k)
    (F : ℕ → ℝ) (E : ℝ)
    (hh : ∀ j ∈ Finset.Ico k (2*k), ∀ y ∈ Icc ((n:ℝ)*j) ((n:ℝ)*↑(j+1:ℕ)),
      |Δ a y - F j| ≤ E) :
    |XiVariation.P a ((n:ℝ)*k) - stencil n k F| ≤ E/2 := by
  let x := fun i : ℕ => (n:ℝ)*i
  have h0 : 0 < x k := by unfold x; positivity
  have h2 : x (2*k) = 2*x k := by unfold x; push_cast; ring
  have mono : Monotone x := by intro i j hij; unfold x; gcongr
  have hab (j : ℕ) (hj : j ∈ Finset.Ico k (2*k)) :
      Icc (x j) (x (j+1)) ⊆ Icc (x k) (2*x k) := by
    rw [← h2]
    exact Icc_subset_Icc (mono (Finset.mem_Ico.mp hj).1) (mono (Finset.mem_Ico.mp hj).2)
  have di (j : ℕ) (hj : j ∈ Finset.Ico k (2*k)) :
      IntervalIntegrable (fun y => Δ a y/y^2) volume (x j) (x (j+1)) := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le (mono (Nat.le_succ j))]
    exact (delta_int a h0).mono_set (hab j hj)
  have ci (b : ℝ) (j : ℕ) (hj : j ∈ Finset.Ico k (2*k)) :
      IntervalIntegrable (fun y : ℝ => b/y^2) volume (x j) (x (j+1)) := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le (mono (Nat.le_succ j))]
    exact continuousOn_const.div (continuousOn_id.pow 2)
      (fun z hz => pow_ne_zero 2 (h0.trans_le (hab j hj hz).1).ne')
  have hd := intervalIntegral.sum_integral_adjacent_intervals_Ico (a:=x) (μ:=volume) (f:=fun y => Δ a y/y^2)
    (show k ≤ 2*k by omega) (fun j hj => di j (Finset.mem_Ico.mpr hj))
  have hc := intervalIntegral.sum_integral_adjacent_intervals_Ico (a:=x) (μ:=volume) (f:=fun y : ℝ => E/y^2)
    (show k ≤ 2*k by omega) (fun j hj => ci E j (Finset.mem_Ico.mpr hj))
  rw [h2] at hd hc
  rw [rectangle h0 (by linarith)] at hc
  rw [identity a h0]
  change |x k * (∫ y in x k..2*x k, Δ a y/y^2) -
    x k * (∑ j ∈ Finset.Ico k (2*k), F j * (1/x j - 1/x (j+1)))| ≤ _
  rw [← hd,← mul_sub,abs_mul,abs_of_pos h0,← Finset.sum_sub_distrib]
  apply le_trans (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) h0.le)
  have heq : x k * (E*(1/x k-1/(2*x k))) = E/2 := by field_simp; ring
  rw [← heq,← hc]
  apply mul_le_mul_of_nonneg_left _ h0.le
  apply Finset.sum_le_sum
  intro j hj
  have hp := h0.trans_le (mono (Finset.mem_Ico.mp hj).1)
  have hle := mono (Nat.le_succ j)
  rw [← rectangle hp hle,← intervalIntegral.integral_sub (di j hj) (ci (F j) j hj)]
  refine (intervalIntegral.abs_integral_le_integral_abs hle).trans ?_
  apply intervalIntegral.integral_mono_on hle ((di j hj).sub (ci (F j) j hj)).abs (ci E j hj)
  intro y hy
  simp only [← sub_div,abs_div, abs_of_nonneg (sq_nonneg y)]
  exact div_le_div_of_nonneg_right (hh j hj y hy) (sq_nonneg y)

#print axioms quadrature
end XiTent
end
