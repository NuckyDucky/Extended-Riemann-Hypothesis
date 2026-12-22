import GreenDeepSigns

/-! Fractional coverage of retained cells by opposite peak pairs.
Each transition has a separate capacity on each of its two endpoints.
The signed sum is taken before the absolute value. -/
noncomputable section
namespace GreenRunPeaks
open Finset PrimeHorn PrimeHorn.AllRanks GreenWaveCell GreenDeepSigns GreenRankCarry

def move (i j : ℕ) := ∑ k ∈ Ico (i+1) (j+1), increment k

theorem opposite (P : PlaceChoices) {i j : ℕ} (hij : i < j)
    (hs : X i * X j ≤ 0) : |move i j| = |X i| + |X j| := by
  have h := travel P (Nat.succ_le_succ hij.le)
  rw [decode, decode] at h
  change Y (j+1) = Y (i+1) + move i j at h
  rw [next_score,next_score] at h
  have he : move i j = X j - X i := by linarith
  rw [he]
  rcases mul_nonpos_iff.mp hs with ⟨hp,hn⟩ | ⟨hn,hp⟩
  · rw [abs_of_nonpos (sub_nonpos.mpr (hn.trans hp)), abs_of_nonneg hp, abs_of_nonpos hn]
    ring
  · rw [abs_of_nonneg (sub_nonneg.mpr (hn.trans hp)), abs_of_nonpos hn, abs_of_nonneg hp]
    ring

theorem half (u v : ℝ) :
    2 * price u v ≤ ∑ k ∈ retained u v, h u v k * |X k| := by
  have he : above u v + below u v = ∑ k ∈ retained u v, h u v k * |X k| := by
    rw [above, below, ← sum_add_distrib]
    refine sum_congr rfl fun k _ => ?_
    rw [show h u v k * |X k| = |h u v k * X k| by
      rw [abs_mul,abs_of_nonneg (h_nonneg _ _ _)]]
    rcases le_total 0 (h u v k * X k) with e | e
    · rw [max_eq_left e, max_eq_right (neg_nonpos.mpr e), abs_of_nonneg e, add_zero]
    · rw [max_eq_right e, max_eq_left (neg_nonneg.mpr e), abs_of_nonpos e, zero_add]
  rw [← he, price, two_mul]
  exact add_le_add (min_le_left _ _) (min_le_right _ _)

variable {ι : Type*} (S : Finset ι) (i j : ι → ℕ) (w : ι → ℝ)

/-- Assign portions of a cell's actual clipped width to peaks dominating
its amplitude. Unused capacity and overlapping transition intervals are allowed. -/
structure Cover (u v : ℝ) (a b : ι → ℕ → ℝ) : Prop where
  order : ∀ e ∈ S, i e < j e
  signs : ∀ e ∈ S, X (i e) * X (j e) ≤ 0
  widths : ∀ k ∈ retained u v, h u v k ≤ ∑ e ∈ S, (a e k + b e k)
  left : ∀ e ∈ S, ∀ k ∈ retained u v, 0 ≤ a e k ∧ (0 < a e k → |X k| ≤ |X (i e)|)
  right : ∀ e ∈ S, ∀ k ∈ retained u v, 0 ≤ b e k ∧ (0 < b e k → |X k| ≤ |X (j e)|)
  capL : ∀ e ∈ S, ∑ k ∈ retained u v, a e k ≤ w e
  capR : ∀ e ∈ S, ∑ k ∈ retained u v, b e k ≤ w e

private theorem endpoint {T : Finset ℕ} {p : ℕ} {c : ℕ → ℝ} {W : ℝ}
    (hd : ∀ k ∈ T, 0 ≤ c k ∧ (0 < c k → |X k| ≤ |X p|))
    (hc : ∑ k ∈ T, c k ≤ W) :
    ∑ k ∈ T, c k * |X k| ≤ W * |X p| := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hc (abs_nonneg _))
  rw [sum_mul]
  apply sum_le_sum
  intro k hk
  obtain ⟨hh,hd'⟩ := hd k hk
  rcases hh.eq_or_lt with he|hp
  · rw [← he,zero_mul,zero_mul]
  exact mul_le_mul_of_nonneg_left (hd' hp) hh

variable (P : PlaceChoices) {u v : ℝ} {a b : ι → ℕ → ℝ}

include P in theorem cover_mass (H : Cover S i j w u v a b) :
    ∑ k ∈ retained u v, h u v k * |X k| ≤ ∑ e ∈ S, w e * |move (i e) (j e)| := by
  calc
    _ ≤ ∑ k ∈ retained u v, ∑ e ∈ S, (a e k + b e k) * |X k| := by
      refine sum_le_sum fun k hk => ?_
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right (H.widths k hk) (abs_nonneg _)
    _ ≤ _ := by
      rw [sum_comm]
      refine sum_le_sum fun e he => ?_
      rw [opposite P (H.order e he) (H.signs e he), mul_add]
      simp only [add_mul, sum_add_distrib]
      exact add_le_add (endpoint (H.left e he) (H.capL e he))
        (endpoint (H.right e he) (H.capR e he))

theorem bound (hu : 0 ≤ u) (hv : u ≤ v) (H : Cover S i j w u v a b) :
    area P u v ≤ 4*(u+3) + (∑ e ∈ S, w e * |move (i e) (j e)|)/2 := by
  linarith only [(band P hu hv).2, half u v, cover_mass S i j w P H]

#print axioms opposite
#print axioms half
#print axioms cover_mass
#print axioms bound
end GreenRunPeaks
