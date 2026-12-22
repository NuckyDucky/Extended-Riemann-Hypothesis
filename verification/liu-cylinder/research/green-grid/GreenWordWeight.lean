import GreenWordTraffic

/-! An antitone majorant for the clipped cell weights. We extend the first
full cell weight backwards to zero so that only prefix estimates are needed. -/
noncomputable section
namespace GreenWordWeight
open Finset GreenWaveCell
open private clippedLogEndpoint from DyadicCellArea

def root (k : ℕ) := Real.sqrt (k : ℝ)
def potential (k : ℕ) := 2 / root k
def width (k : ℕ) := potential k - potential (k+1)
def cap (N k : ℕ) := width (max N k)

theorem root_pos {k : ℕ} (hk : 0 < k) : 0 < root k := by
  unfold root
  positivity

theorem root_mono : Monotone root := fun _ _ h => Real.sqrt_le_sqrt (Nat.cast_le.mpr h)

theorem width_eq {k : ℕ} (hk : 0 < k) :
    width k = 2 / (root k * root (k+1) * (root k + root (k+1))) := by
  have a := root_pos hk
  have b := root_pos (Nat.succ_pos k)
  have e : root (k+1)^2 - root k^2 = 1 := by
    unfold root
    rw [Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
    push_cast
    ring
  rw [width,potential,potential]
  field_simp
  linarith only [e]

theorem cap_nonneg {N : ℕ} (hn : 0 < N) (k : ℕ) : 0 ≤ cap N k := by
  rw [cap,width_eq (hn.trans_le (le_max_left _ _))]
  unfold root
  positivity

theorem cap_anti {N : ℕ} (hn : 0 < N) : Antitone (cap N) := by
  intro i j hij
  have h := max_le_max (le_refl N) hij
  have hi := hn.trans_le (le_max_left N i)
  rw [cap,cap,width_eq hi,width_eq (hi.trans_le h)]
  have hh := root_pos hi
  have hs := root_pos (Nat.succ_pos (max N i))
  have hj := root_mono h
  have ht := root_mono (Nat.succ_le_succ h)
  exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
    (mul_le_mul (mul_le_mul hj ht hs.le (hh.le.trans hj)) (add_le_add hj ht)
      (by positivity) (mul_nonneg (hh.le.trans hj) (hs.le.trans ht)))

theorem first {N : ℕ} (hn : 0 < N) : (N:ℝ) * width N ≤ 1 / root N := by
  have a := root_pos hn
  have b := root_pos (Nat.succ_pos N)
  have h := root_mono (Nat.le_succ N)
  have hs : (N:ℝ) = root N * root N := by
    rw [← sq,root,Real.sq_sqrt (by positivity)]
  rw [width_eq hn,hs]
  calc
    _ ≤ root N * root N * (2 / (root N * root N * (root N + root N))) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
        (mul_le_mul (mul_le_mul_of_nonneg_left h a.le) (add_le_add_right h _)
          (by positivity) (by positivity))
    _ = _ := by field_simp; ring

theorem total {N n : ℕ} (hn : 0 < N) (hN : N ≤ n) :
    (∑ k ∈ range n, cap N k) ≤ 3 / root N := by
  have h₁ : (∑ k ∈ range N, cap N k) = (N:ℝ) * width N := by
    simpa only [sum_const,card_range,nsmul_eq_mul] using
      (sum_congr (rfl : range N = range N) fun k hk =>
        show cap N k = width N by rw [cap,max_eq_left (mem_range.mp hk).le])
  have h₂ : (∑ k ∈ Ico N n, cap N k) = potential N - potential n := by
    have he : (∑ k ∈ Ico N n, (potential (k+1) - potential k)) =
        potential n - potential N := by
      rw [sum_Ico_eq_sub _ hN,sum_range_sub,sum_range_sub]
      ring
    rw [← neg_sub,← he,← sum_neg_distrib]
    exact sum_congr rfl fun k hk => by rw [cap,max_eq_right (mem_Ico.mp hk).1,width,neg_sub]
  rw [sum_Ico_eq_sub _ hN] at h₂
  have hp : 0 ≤ potential n := by unfold potential root; positivity
  have hs : potential N + 1 / root N = 3 / root N := by unfold potential; ring
  linarith only [h₁,h₂,hp,hs,first hn]

theorem clipped {u v : ℝ} (hu : 0 ≤ u) {k : ℕ} (hk : k ∈ s u v) :
    h u v k ≤ cap ⌊Real.exp u⌋₊ k := by
  obtain ⟨hl,hr⟩ := mem_Ico.mp hk
  have hn : 1 ≤ ⌊Real.exp u⌋₊ := Nat.le_floor (by simpa using Real.one_le_exp hu)
  have hpos : 0 < (k:ℝ) := Nat.cast_pos.mpr (hn.trans hl)
  have hlo : Real.log (k:ℝ) ≤ clippedLogEndpoint u v k :=
    le_max_of_le_right (le_min ((Real.log_le_iff_le_exp hpos).mpr (Nat.lt_ceil.mp hr).le) le_rfl)
  have hh : Real.exp u < ((k+1:ℕ):ℝ) := by
    push_cast
    exact (Nat.lt_floor_add_one _).trans_le (add_le_add_left (Nat.cast_le.mpr hl) _)
  have hhi : clippedLogEndpoint u v (k+1) ≤ Real.log ((k+1:ℕ):ℝ) :=
    max_le ((Real.le_log_iff_exp_le (by positivity)).mpr hh.le) (min_le_right _ _)
  have logroot (j : ℕ) (hj : 0 < (j:ℝ)) :
      potential j = 2 * Real.exp (-(1/2:ℝ) * Real.log j) := by
    rw [show -(1/2:ℝ)*Real.log j = -(Real.log j / 2) by ring, Real.exp_neg,
      Real.exp_half,Real.exp_log hj,potential,root,div_eq_mul_inv]
  rw [cap,max_eq_right hl,width,logroot k hpos,logroot _ (by positivity),← mul_sub,h]
  exact mul_le_mul_of_nonneg_left (sub_le_sub
    (Real.exp_le_exp.mpr (by linarith only [hlo]))
    (Real.exp_le_exp.mpr (by linarith only [hhi]))) (by norm_num)

theorem abel (f w : ℕ → ℝ) (hw : Antitone w) (hp : ∀ k, 0 ≤ w k)
    (C : ℝ) (hf : ∀ n : ℕ, (∑ k ∈ range n, f k) ≤ C * n) (n : ℕ) :
    ∑ k ∈ range n, w k * f k ≤ C * ∑ k ∈ range n, w k := by
  have aux (j : ℕ) : w j * (C*j - ∑ k ∈ range j, f k) ≤
      C * (∑ k ∈ range j, w k) - ∑ k ∈ range j, w k * f k := by
    induction j with
    | zero => simp
    | succ j ih =>
      have e := mul_le_mul_of_nonneg_right (hw (Nat.le_succ j)) (sub_nonneg.mpr (hf (j+1)))
      rw [sum_range_succ,Nat.cast_succ] at e
      rw [sum_range_succ,sum_range_succ,sum_range_succ,Nat.cast_succ]
      linarith only [e,ih]
  exact sub_nonneg.mp ((mul_nonneg (hp n) (sub_nonneg.mpr (hf n))).trans (aux n))

#print axioms root_pos
#print axioms root_mono
#print axioms width_eq
#print axioms cap_nonneg
#print axioms cap_anti
#print axioms first
#print axioms total
#print axioms clipped
#print axioms abel
end GreenWordWeight
