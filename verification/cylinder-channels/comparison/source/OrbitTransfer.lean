import OrbitBands
import OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Round.Sampling

/-!
A positive trim separates the selected cells strictly. Each prime in the
read band contributes its weight once, independently of the sign.
-/

namespace FieldTarget.OrbitTransfer

open Finset Real
open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Round

variable {B δ : ℝ} {N : ℕ} {g : Mesh B N} {a : Fin N → ℤ} {core : Band}

/-- Exact reading on the finite sample, allowing signed weights. -/
theorem exact_sum (hδ : 0 < δ) (hc : OrbitBands.Reads g a δ core)
    (P : Finset Nat.Primes) (w : Nat.Primes → ℝ) {s X : ℝ} (hs : 0 < s) (hX : 0 < X) :
    (∑ i, g.score P (fun p => Real.log p.val - Real.log X) w δ i (a i) (Real.log s)) =
      ∑ p ∈ P, if p ∈ core.primes (s / X) then w p else 0 := by
  unfold Mesh.score
  rw [sum_comm]
  apply sum_congr rfl
  intro p _
  have hp : 0 < (p.val : ℝ) := by exact_mod_cast p.property.pos
  have hsx : 0 < s / X := div_pos hs hX
  have he : log (s / X * p.val) = log p.val - log X + log s := by
    rw [log_mul hsx.ne' hp.ne', log_div hs.ne' hX.ne']
    ring
  let hit (i : Fin N) := g.left i (a i) + δ ≤ log p.val - log X + log s ∧
    log p.val - log X + log s ≤ g.right i (a i) - δ
  have hm : p ∈ core.primes (s / X) ↔ ∃ i, hit i := by
    rw [Band.mem_primes, hc _, and_iff_right (mul_pos hsx hp), he]
  by_cases h : p ∈ core.primes (s / X)
  · obtain ⟨i, hi⟩ := hm.mp h
    rw [ite_eq_left h, sum_eq_single_of_mem i (mem_univ i)]
    · exact ite_eq_left hi
    · intro j _ hji
      apply ite_eq_right
      rintro ⟨hl, hr⟩
      rcases g.separated hji (a j) (a i) with e | e <;>
        linarith only [e, hl, hr, hi.1, hi.2, hδ]
  · rw [ite_eq_right h]
    exact sum_eq_zero fun i _ => ite_eq_right fun hi => h (hm.mpr ⟨i, hi⟩)

/-- The sampled reading is a lower bound for nonnegative weights. -/
theorem below (hδ : 0 < δ) (hc : OrbitBands.Reads g a δ core)
    (P : Finset Nat.Primes) {w : Nat.Primes → ℝ} (hw : ∀ p, 0 ≤ w p)
    {s X : ℝ} (hs : 0 < s) (hX : 0 < X) :
    (∑ i, g.score P (fun p => Real.log p.val - Real.log X) w δ i (a i) (Real.log s)) ≤
      core.weight (s / X) w := by
  rw [exact_sum hδ hc P w hs hX, ← sum_filter, Band.weight]
  exact sum_le_sum_of_subset_of_nonneg (fun _ h => (mem_filter.mp h).2) (fun p _ _ => hw p)

end FieldTarget.OrbitTransfer

#print axioms FieldTarget.OrbitTransfer.exact_sum
#print axioms FieldTarget.OrbitTransfer.below
