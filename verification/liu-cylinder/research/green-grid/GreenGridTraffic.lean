import GreenGridSample

/-! Transfer a uniform prefix discrepancy to the signed sum for every field.
The error does not depend on the window's right endpoint or the grid. -/
noncomputable section
namespace GreenGrid
open Finset GreenMix GreenWaveCell FieldTarget GreenTower
open GreenFixedMotion GreenWordWeight
open private clippedLogEndpoint from DyadicCellArea
open scoped Classical

theorem tail_bound {d w : ℕ → ℝ} (hw : Antitone w) (hp : ∀ i, 0 ≤ w i)
    (hd : ∀ n, 0 ≤ ∑ i ∈ range n, d i ∧ (∑ i ∈ range n, d i) ≤ 2)
    {j n : ℕ} (hjn : j ≤ n) :
    |∑ i ∈ Ico j n, w i * d i| ≤ 2 * w j := by
  have hs (m : ℕ) (hm : j ≤ m) : |∑ i ∈ Ico j m, d i| ≤ 2 := by
    rw [sum_Ico_eq_sub d hm,abs_le]
    constructor <;> linarith only [(hd j).1,(hd j).2,(hd m).1,(hd m).2]
  have aux (m : ℕ) (hm : j ≤ m) :
      |(∑ i ∈ Ico j m, w i * d i) - w m * ∑ i ∈ Ico j m, d i| ≤
        2 * (w j - w m) := by
    induction m,hm using Nat.le_induction with
    | base => simp
    | succ m hm ih =>
      rw [sum_Ico_succ_top hm,sum_Ico_succ_top hm]
      have ht := mul_le_mul_of_nonneg_left (hs (m+1) (by omega))
        (sub_nonneg.mpr (hw (Nat.le_succ m)))
      rw [sum_Ico_succ_top hm] at ht
      have ht' : |(w m-w (m+1))*((∑ i ∈ Ico j m, d i)+d m)| ≤ (w m-w (m+1))*2 := by
        rwa [abs_mul,abs_of_nonneg (sub_nonneg.mpr (hw (Nat.le_succ m)))]
      rw [abs_le] at ih ht' ⊢
      constructor <;> linarith only [ih.1,ih.2,ht'.1,ht'.2]
  have hh := aux n hjn
  have ht : |w n * ∑ i ∈ Ico j n, d i| ≤ w n * 2 := by
    rw [abs_mul,abs_of_nonneg (hp n)]
    exact mul_le_mul_of_nonneg_left (hs n hjn) (hp n)
  rw [abs_le] at hh ht ⊢
  constructor <;> linarith only [hh.1,hh.2,ht.1,ht.2]

theorem move (L : Type) [Field L] [NumberField L] {d : ℕ → ℝ}
    (hd : ∀ n, 0 ≤ ∑ i ∈ range n, d i ∧ (∑ i ∈ range n, d i) ≤ 2)
    {N M : ℕ} (hN : 0 < N) (hm : N ≤ M) :
    |∑ i ∈ range M, cap N i * d i * centeredSplitPrimeCellScore L i| ≤
      6 * rate L / root N := by
  have eq (i : ℕ) (hi : i ∈ range M) :
      cap N i * d i * centeredSplitPrimeCellScore L i =
      ∑ j ∈ range M, if j ≤ i then cap N i * d i * inc L j else 0 := by
    rw [score,← sum_filter,show (range M).filter (fun j => j ≤ i) = range (i+1) by
      ext j
      simp only [mem_filter,mem_range]
      have := mem_range.mp hi
      omega,mul_sum]
  rw [sum_congr rfl eq,sum_comm]
  have h := rate_pos L
  refine (abs_sum_le_sum_abs _ _).trans (le_trans (b :=
    ∑ j ∈ range M, 2 * (cap N j * |inc L j|)) (sum_le_sum ?_) ?_)
  · intro j hj
    rw [← sum_filter,show (range M).filter (fun i => j ≤ i) = Ico j M by
      ext i; simp [and_comm],← sum_mul,abs_mul,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (tail_bound (cap_anti hN) (cap_nonneg hN) hd
      (mem_range.mp hj).le) (abs_nonneg _)
  · rw [← mul_sum]
    have e := (abel (fun i => |inc L i|) (cap N) (cap_anti hN) (cap_nonneg hN)
      _ (traffic L) M).trans (mul_le_mul_of_nonneg_left (GreenWordWeight.total hN hm) h.le)
    exact (mul_le_mul_of_nonneg_left e (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring)

variable {K : Type} [Field K] [NumberField K] {a b p : ℝ} {T U : Finset ℕ}

theorem full_weight (ha : 0 ≤ a) (hf : Full a b T) {i : ℕ} (hi : i ∈ T) :
    h a b i = cap ⌊Real.exp a⌋₊ i := by
  have hl := (mem_Ico.mp (hf.1 hi)).1
  have hn : 1 ≤ ⌊Real.exp a⌋₊ := Nat.le_floor (by simpa using Real.one_le_exp ha)
  have hp : 0 < (i:ℝ) := Nat.cast_pos.mpr (hn.trans hl)
  have hlog : Real.log (i:ℝ) ≤ Real.log ((i+1:ℕ):ℝ) := Real.log_le_log hp (by simp)
  obtain ⟨h1,h2⟩ := hf.2 i hi
  have e (n : ℕ) (hx : a ≤ Real.log (n:ℝ)) (hy : Real.log (n:ℝ) ≤ b) :
      clippedLogEndpoint a b n = Real.log n :=
    (congrArg (max a) (min_eq_right hy)).trans (max_eq_right hx)
  have logroot (j : ℕ) (hj : 0 < (j:ℝ)) :
      potential j = 2 * Real.exp (-(1/2:ℝ) * Real.log j) := by
    rw [show -(1/2:ℝ)*Real.log j = -(Real.log j / 2) by ring,Real.exp_neg,
      Real.exp_half,Real.exp_log hj,potential,root,div_eq_mul_inv]
  rw [GreenWordWeight.cap,max_eq_right hl,width,logroot i hp,logroot _ (by positivity),← mul_sub,h,
    e i h1 (hlog.trans h2),e (i+1) (h1.trans hlog) h2]

theorem estimate (E : Over K) (ha : 0 ≤ a) (hab : a ≤ b) (hf : Full a b T)
    (hu : Full a b U) (hd : ∀ n, 0 ≤ p * count T n - count U n ∧
      p * count T n - count U n ≤ 2) :
    |p * GreenMix.total E a b T - GreenMix.total E a b U| ≤
      6 * rate E.M / root ⌊Real.exp a⌋₊ := by
  let N := ⌊Real.exp a⌋₊
  let M := ⌈Real.exp b⌉₊
  have hn : 0 < N := Nat.le_floor (by simpa using Real.one_le_exp ha)
  have hm : N ≤ M := by
    exact_mod_cast (Nat.floor_le (Real.exp_nonneg a)).trans
      ((Real.exp_le_exp.mpr hab).trans (Nat.le_ceil (Real.exp b)))
  let d := fun i => p * (if i ∈ T then (1:ℝ) else 0) - (if i ∈ U then (1:ℝ) else 0)
  have hD (n : ℕ) : 0 ≤ ∑ i ∈ range n, d i ∧ (∑ i ∈ range n, d i) ≤ 2 := by
    simp only [d,sum_sub_distrib,← mul_sum]
    exact hd n
  have eq (V : Finset ℕ) (hv : Full a b V) :
      GreenMix.total E a b V = ∑ i ∈ range M,
        cap N i * (if i ∈ V then (1:ℝ) else 0) * centeredSplitPrimeCellScore E.M i := by
    simp only [mul_ite,mul_zero,mul_one,ite_mul,zero_mul,← sum_filter]
    rw [show (range M).filter (fun i => i ∈ V) = V by
      ext i
      rw [mem_filter,and_iff_right_of_imp (fun hi => mem_range.mpr (mem_Ico.mp (hv.1 hi)).2)]]
    exact sum_congr rfl fun i hi => congrArg (· * centeredSplitPrimeCellScore E.M i)
      (full_weight ha hv hi)
  rw [eq T hf,eq U hu,mul_sum,← sum_sub_distrib]
  refine le_trans (le_of_eq (congrArg abs (sum_congr rfl ?_))) (move E.M hD hn hm)
  intro i _
  unfold d
  ring

#print axioms tail_bound
#print axioms move
#print axioms full_weight
#print axioms estimate
end GreenGrid
