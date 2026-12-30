import GreenFieldPulse

noncomputable section
namespace GreenFixedSuffix
open FieldTarget DyadicPrimeWindow Finset GreenFieldPulse Real
open scoped Classical

variable (L : Type) [Field L] [NumberField L]

def step (k : ℕ) := log ((k+1 : ℕ) : ℝ) - log k

def deficit (i k : ℕ) : ℝ :=
  ∑ n ∈ (cellIndices i).filter (fun n => k < n),
    (1 / log n - (Module.finrank ℚ L : ℝ) *
      (if n.Prime then (if rationalPrimeSplitsCompletely L n then 1 else 0) else 0))

theorem telescope (m : ℕ) : ∑ k ∈ range m, step k = log m := by
  unfold step
  rw [sum_range_sub (fun k : ℕ => log k) m]
  simp

theorem cell_eq {i M : ℕ} (hi : 3 ≤ i) (hm : i ≤ M) :
    centeredSplitPrimeCellScore L i = ∑ k ∈ range M, step k * deficit L i k := by
  rw [← GreenFieldPulse.cell]
  simp only [deficit, sum_filter, mul_sum, mul_ite, mul_zero]
  rw [sum_comm (s := range M)]
  refine sum_congr rfl fun n hn => ?_
  obtain ⟨h₁,h₂⟩ := mem_filter.mp hn
  have hn' := mem_range.mp h₁
  have hlog : log (n : ℝ) ≠ 0 := (log_pos (by exact_mod_cast (show 1 < n by omega))).ne'
  rw [← sum_filter, show (range M).filter (fun k => k < n) = range n by
    ext k
    simp only [mem_filter,mem_range]
    omega, ← sum_mul, telescope]
  unfold coeff
  split_ifs <;> field_simp <;> ring

theorem common_eq (S : Finset ℕ) (w : ℕ → ℝ) {M : ℕ}
    (hs : ∀ i ∈ S, 3 ≤ i ∧ i ≤ M) :
    ∑ i ∈ S, w i * centeredSplitPrimeCellScore L i =
      ∑ k ∈ range M, step k * ∑ i ∈ S, w i * deficit L i k := by
  simp only [mul_sum]
  rw [sum_comm (s := range M)]
  refine sum_congr rfl fun i hi => ?_
  rw [cell_eq L (hs i hi).1 (hs i hi).2, mul_sum]
  exact sum_congr rfl fun k _ => mul_left_comm _ _ _

theorem select {M : ℕ} (hm : 3 ≤ M) (D : ℕ → ℝ) {A : ℝ}
    (ha : A < ∑ k ∈ range M, step k * D k) :
    ∃ k < M, A / log M < D k := by
  have hlog : log (M : ℝ) ≠ 0 := (log_pos (by exact_mod_cast (show 1 < M by omega))).ne'
  by_contra! h
  apply ha.not_ge
  calc
    _ ≤ ∑ k ∈ range M, step k * (A / log M) := by
      refine sum_le_sum fun k hk => mul_le_mul_of_nonneg_left (h k (mem_range.mp hk)) ?_
      unfold step
      cases k with
      | zero => simp
      | succ j => exact sub_nonneg.mpr (log_le_log (by positivity) (by exact_mod_cast Nat.le_succ _))
    _ = A := by rw [← sum_mul,telescope]; field_simp

theorem witness {i : ℕ} (hi : 3 ≤ i) {A : ℝ}
    (ha : A < centeredSplitPrimeCellScore L i) :
    ∃ k < i, A / log i < deficit L i k :=
  select hi (deficit L i) (by rw [← cell_eq L hi le_rfl]; exact ha)

theorem common (S : Finset ℕ) (w : ℕ → ℝ) {M : ℕ} (hm : 3 ≤ M)
    (hs : ∀ i ∈ S, 3 ≤ i ∧ i ≤ M) {A : ℝ}
    (ha : A < ∑ i ∈ S, w i * centeredSplitPrimeCellScore L i) :
    ∃ k < M, A / log M < ∑ i ∈ S, w i * deficit L i k :=
  select hm (fun k => ∑ i ∈ S, w i * deficit L i k)
    (by rw [← common_eq L S w hs]; exact ha)

#print axioms telescope
#print axioms cell_eq
#print axioms common_eq
#print axioms select
#print axioms witness
#print axioms common
end GreenFixedSuffix
