import GreenMixBasic

noncomputable section
namespace GreenMix
open GreenWaveCell FieldTarget GreenWordWeight GreenFixedMotion Finset
open private clippedLogEndpoint from DyadicCellArea

theorem cell_decay (L : Type) [Field L] [NumberField L] {a b : ℝ}
    (ha : 0 ≤ a) {i : ℕ} (hi : i ∈ s a b) :
    |h a b i * centeredSplitPrimeCellScore L i| ≤ 2 * rate L / Real.sqrt i := by
  have hl := (mem_Ico.mp hi).1
  have hn : 1 ≤ ⌊Real.exp a⌋₊ := Nat.le_floor (by simpa using Real.one_le_exp ha)
  have hp : 0 < i := hn.trans hl
  have ht := rate_pos L
  have hw := clipped ha hi
  rw [cap,max_eq_right hl] at hw
  have hw' := (mul_le_mul_of_nonneg_left hw (Nat.cast_nonneg i)).trans (first hp)
  rw [abs_mul,abs_of_nonneg (h_nonneg _ _ _),GreenFixedMotion.score]
  refine (mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans (traffic L (i+1)))
    (h_nonneg _ _ _)).trans ?_
  have hi' : (1:ℝ) ≤ i := by exact_mod_cast hp
  push_cast
  calc
    _ ≤ h a b i * (rate L * (2*i)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) ht.le) (h_nonneg _ _ _)
    _ = 2 * rate L * (i * h a b i) := by ring
    _ ≤ 2 * rate L * (1 / root i) := mul_le_mul_of_nonneg_left hw' (by positivity)
    _ = _ := by unfold root; ring

theorem bounded_cell (L : Type) [Field L] [NumberField L] :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a b : ℝ, 1 ≤ a → ∀ i ∈ s a b,
      |h a b i * centeredSplitPrimeCellScore L i| ≤ C := by
  have ht := rate_pos L
  refine ⟨2 * rate L,by positivity,fun a b ha i hi => (cell_decay L (by linarith) hi).trans ?_⟩
  have hn : 1 ≤ ⌊Real.exp a⌋₊ := Nat.le_floor (by simpa using Real.one_le_exp (show 0 ≤ a by linarith))
  have hp : (1:ℝ) ≤ i := by exact_mod_cast hn.trans (mem_Ico.mp hi).1
  exact div_le_self (by positivity) (by simpa using Real.sqrt_le_sqrt hp)

theorem full_interior {a b : ℝ} (hab : a+1 ≤ b-1) (ha : 1 ≤ a)
    {i : ℕ} (hi : i ∈ s (a+1) (b-1)) :
    i ∈ s a b ∧ a ≤ Real.log (i:ℝ) ∧ Real.log ((i+1:ℕ):ℝ) ≤ b ∧
      h (a+1) (b-1) i ≤ h a b i := by
  obtain ⟨hl,hr⟩ := mem_Ico.mp hi
  have hmem : i ∈ s a b := mem_Ico.mpr
    ⟨(Nat.floor_mono (Real.exp_le_exp.mpr (by linarith))).trans hl,
      hr.trans_le (Nat.ceil_mono (Real.exp_le_exp.mpr (by linarith)))⟩
  have hlo : Real.exp a ≤ (i:ℝ) := by
    have hcast : (⌊Real.exp (a+1)⌋₊ : ℝ) ≤ i := Nat.cast_le.mpr hl
    linarith [GreenWordInterior.margin a,Real.one_le_exp (show 0 ≤ a by linarith),
      Nat.lt_floor_add_one (Real.exp (a+1))]
  have hhi : ((i+1:ℕ):ℝ) ≤ Real.exp b := by
    push_cast
    have h := GreenWordInterior.margin (b-1)
    rw [sub_add_cancel] at h
    linarith [Nat.lt_ceil.mp hr,Real.one_le_exp (show 0 ≤ b-1 by linarith)]
  have hp := (Real.exp_pos a).trans_le hlo
  have hx := (Real.le_log_iff_exp_le hp).mpr hlo
  have hy := (Real.log_le_iff_le_exp (by positivity : 0 < ((i+1:ℕ):ℝ))).mpr hhi
  refine ⟨hmem,hx,hy,?_⟩
  have hlog : Real.log (i:ℝ) ≤ Real.log ((i+1:ℕ):ℝ) :=
    Real.log_le_log hp (by simp)
  have e (n : ℕ) (hx : a ≤ Real.log (n:ℝ)) (hy : Real.log (n:ℝ) ≤ b) :
      clippedLogEndpoint a b n = Real.log n :=
    (congrArg (max a) (min_eq_right hy)).trans (max_eq_right hx)
  have low : Real.log (i:ℝ) ≤ clippedLogEndpoint (a+1) (b-1) i :=
    le_max_of_le_right (le_min ((Real.log_le_iff_le_exp hp).mpr (Nat.lt_ceil.mp hr).le) le_rfl)
  have high : clippedLogEndpoint (a+1) (b-1) (i+1) ≤ Real.log ((i+1:ℕ):ℝ) := by
    apply max_le _ (min_le_right _ _)
    apply (Real.le_log_iff_exp_le (by positivity)).mpr
    push_cast
    exact (Nat.lt_floor_add_one _).le.trans (add_le_add_left (Nat.cast_le.mpr hl) _)
  unfold h
  rw [e i hx (hlog.trans hy),e (i+1) (hx.trans hlog) hy]
  exact mul_le_mul_of_nonneg_left (sub_le_sub (Real.exp_le_exp.mpr (by linarith))
    (Real.exp_le_exp.mpr (by linarith))) (by norm_num)

#print axioms cell_decay
#print axioms bounded_cell
#print axioms full_interior
end GreenMix

