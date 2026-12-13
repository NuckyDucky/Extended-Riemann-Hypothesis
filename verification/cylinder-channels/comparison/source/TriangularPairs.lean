import SharpPairs

namespace FieldTarget.PrimePairs
open Finset Filter Real
open private clippedLogEndpoint from DyadicCellArea
open scoped Classical
noncomputable section

/-- Each ordered pair contributes once for every translation containing both points. -/
private theorem translate_count {p q m : ℕ} (hp : p ≤ m) (_hq : q ≤ m) (T : ℕ)
    (x y : ℝ) :
    (∑ H ∈ range T, if near H p q then x*y else 0) =
      ∑ r ∈ range (m+T), (if p ≤ r ∧ r < p+T then x else 0) *
        (if q ≤ r ∧ r < q+T then y else 0) := by
  have hl : (range T).filter (fun H => near H p q) =
      Ico (max p q - min p q) T := by
    ext n
    rw [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
    unfold near
    omega
  have hr : (range (m+T)).filter (fun r => (p ≤ r ∧ r < p+T) ∧ (q ≤ r ∧ r < q+T)) =
      Ico (max p q) (min p q+T) := by
    ext n
    simp only [mem_filter, mem_range, mem_Ico]
    omega
  have aux (r : ℕ) : (if p ≤ r ∧ r < p+T then x else 0) *
        (if q ≤ r ∧ r < q+T then y else 0) =
      if (p ≤ r ∧ r < p+T) ∧ (q ≤ r ∧ r < q+T) then x*y else 0 := by
    split_ifs <;> simp_all only [mul_zero, zero_mul] <;> tauto
  simp_rw [aux]
  rw [← sum_filter, ← sum_filter, hl, hr, sum_const, sum_const, Nat.card_Ico, Nat.card_Ico]
  congr 1
  omega

/-- The signed near contribution averaged over initial cutoffs is a sum of squares. -/
theorem near_triangle (a : ℕ → ℝ) (T m : ℕ) :
    (∑ H ∈ range T, ((score a m)^2 - distant a H m)) =
      ∑ r ∈ range (m+T), (∑ p ∈ shell m, if p ≤ r ∧ r < p+T then a p else 0)^2 := by
  have he (H : ℕ) : (score a m)^2 - distant a H m =
      ∑ p ∈ shell m, ∑ q ∈ shell m, if near H p q then a p*a q else 0 := by
    unfold score distant
    rw [sq, sum_mul, ← sum_sub_distrib]
    refine sum_congr rfl fun p _ => ?_
    rw [mul_sum, sum_filter, ← sum_sub_distrib]
    apply sum_congr rfl
    intro q _
    by_cases h : near H p q <;> simp [h]
  have hle {p : ℕ} (hp : p ∈ shell m) : p ≤ m :=
    Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp (mem_filter.mp hp).1).1)
  simp_rw [he, sq, sum_mul, mul_sum]
  rw [sum_comm, sum_comm (s := range (m+T))]
  refine sum_congr rfl fun p hp => ?_
  rw [sum_comm, sum_comm (s := range (m+T))]
  exact sum_congr rfl fun q hq => translate_count (hle hp) (hle hq) T (a p) (a q)

theorem far_average (a : ℕ → ℝ) (T : ℕ) {U V : ℝ} (hu : 0 ≤ U) :
    (∑ H ∈ range T, farIntegral a H U V) ≤
      (T:ℝ) * ∑ m ∈ cells U V, mass U V m * (score a m)^2 := by
  unfold farIntegral
  rw [sum_comm, mul_sum]
  refine sum_le_sum fun m hm => ?_
  have he : 0 ≤ mass U V m := sub_nonneg.mpr (exp_le_exp.mpr
    (neg_le_neg (sub_nonneg.mp (clip_bounds hu hm).2.2.2)))
  have h : 0 ≤ ∑ H ∈ range T, ((score a m)^2 - distant a H m) := by
    rw [near_triangle]
    exact sum_nonneg fun _ _ => sq_nonneg _
  rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul] at h
  rw [← mul_sum, mul_left_comm]
  exact mul_le_mul_of_nonneg_left (sub_nonneg.mp h) he

private theorem abel_nonneg (w f : ℕ → ℝ) (T : ℕ)
    (hw : ∀ i ∈ range T, 0 ≤ w i)
    (hm : ∀ i j : ℕ, i ≤ j → j < T → w j ≤ w i)
    (hf : ∀ n, 0 ≤ ∑ i ∈ range n, f i) :
    0 ≤ ∑ i ∈ range T, w i * f i := by
  have aux (n : ℕ) (hn : n ≤ T) (c : ℝ) (hc : ∀ i < n, c ≤ w i) :
      c * (∑ i ∈ range n, f i) ≤ ∑ i ∈ range n, w i * f i := by
    induction n generalizing c with
    | zero => simp
    | succ n ih =>
      refine (mul_le_mul_of_nonneg_right (hc n (by omega)) (hf (n+1))).trans ?_
      rw [sum_range_succ, sum_range_succ, mul_add]
      exact add_le_add (ih (by omega) (w n) (fun i hi => hm i n hi.le hn)) le_rfl
  simpa only [zero_mul] using aux T le_rfl 0 (fun i hi => hw i (mem_range.mpr hi))

private theorem mass_antitone {U W V : ℝ} (h : U ≤ W) {m : ℕ}
    (hU : 0 ≤ U) (hm : m ∈ cells U V) : mass W V m ≤ mass U V m := by
  let l := clippedLogEndpoint U V m
  let r := clippedLogEndpoint U V (m+1)
  have he (n : ℕ) : clippedLogEndpoint W V n = max W (clippedLogEndpoint U V n) := by
    unfold clippedLogEndpoint
    rw [← max_assoc, max_eq_left h]
  unfold mass
  rw [he, he]
  change exp (-max W l) - exp (-max W r) ≤ exp (-l) - exp (-r)
  by_cases hr : W ≤ r
  · rw [max_eq_right hr]
    exact sub_le_sub (exp_le_exp.mpr (neg_le_neg (le_max_right W l))) le_rfl
  · have hlr : l ≤ r := sub_nonneg.mp (clip_bounds hU hm).2.2.2
    rw [max_eq_left (hlr.trans (le_of_not_ge hr)), max_eq_left (le_of_not_ge hr), sub_self]
    exact sub_nonneg.mpr (exp_le_exp.mpr (neg_le_neg hlr))

/-- Nonnegative cumulative signed near mass with a common right endpoint and
a monotone moving left endpoint. The cutoff zero is included. -/
theorem varying_near_nonneg (a : ℕ → ℝ) (T : ℕ) (U : ℕ → ℝ) (V : ℝ)
    (hu : ∀ H ∈ range T, 0 ≤ U H) (hv : ∀ H ∈ range T, U H ≤ V) (hmono : Monotone U) :
    0 ≤ ∑ H ∈ range T, ((∑ m ∈ cells (U H) V, mass (U H) V m * (score a m)^2) -
      farIntegral a H (U H) V) := by
  let w (m H : ℕ) := if m ∈ cells (U H) V then mass (U H) V m else 0
  let f (m H : ℕ) := (score a m)^2 - distant a H m
  have sub {i j : ℕ} (hij : i ≤ j) : cells (U j) V ⊆ cells (U i) V := by
    intro m hm
    obtain ⟨h1,h2⟩ := mem_Ico.mp hm
    exact mem_Ico.mpr ⟨(Nat.floor_mono (exp_le_exp.mpr (hmono hij))).trans h1,h2⟩
  have hn (m H : ℕ) (hH : H ∈ range T) : 0 ≤ w m H := by
    have _ := hv H hH
    unfold w
    split
    · next hm => exact sub_nonneg.mpr (exp_le_exp.mpr
        (neg_le_neg (sub_nonneg.mp (clip_bounds (hu H hH) hm).2.2.2)))
    · exact le_rfl
  have e (H : ℕ) :
      (∑ m ∈ cells (U H) V, mass (U H) V m * (score a m)^2) - farIntegral a H (U H) V =
        ∑ m ∈ cells (U 0) V, w m H * f m H := by
    unfold farIntegral
    rw [← sum_sub_distrib, ← sum_subset (sub (Nat.zero_le H)) (f := fun m => w m H * f m H)
      (fun m _ hm => by simp [w,hm])]
    exact sum_congr rfl fun m hm => by simp only [w, ite_eq_left hm, f, mul_sub]
  simp_rw [e]
  rw [sum_comm]
  refine sum_nonneg fun m _ => abel_nonneg (w m) (f m) T (hn m) ?_ ?_
  · intro i j hij hj
    by_cases hm : m ∈ cells (U j) V
    · simp only [w,ite_eq_left hm,ite_eq_left (sub hij hm)]
      exact mass_antitone (hmono hij) (hu i (mem_range.mpr (hij.trans_lt hj))) (sub hij hm)
    · rw [show w m j = 0 from ite_eq_right hm]
      exact hn m i (mem_range.mpr (hij.trans_lt hj))
  · intro n
    unfold f
    rw [near_triangle]
    exact sum_nonneg fun _ _ => sq_nonneg _

end
end FieldTarget.PrimePairs
#print axioms FieldTarget.PrimePairs.near_triangle
#print axioms FieldTarget.PrimePairs.far_average

#print axioms FieldTarget.PrimePairs.varying_near_nonneg

