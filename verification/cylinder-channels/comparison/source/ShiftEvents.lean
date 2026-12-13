import ShiftRank
import OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Round.Sampling

namespace FieldTarget.ShiftRank

open Finset OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Round

/-- At fixed trim one finite set of shifts preserves all cell scores,
including for arbitrary signed weights chosen after the representatives. -/
theorem events {ι : Type*} {B : ℝ} {N : ℕ} (g : Mesh B N) (P : Finset ι)
    (x : ι → ℝ) (K : Finset ℤ) (r : ℝ) :
    ∃ T : Finset ℝ, T.card ≤ 2 * (N * K.card * P.card) + 1 ∧
      ∀ t : ℝ, ∃ y ∈ T, ∀ w : ι → ℝ, ∀ i, ∀ k ∈ K,
        g.score P x w r i k t = g.score P x w r i k y := by
  let I := ((univ : Finset (Fin N)) ×ˢ K) ×ˢ P
  let L (a : (Fin N × ℤ) × ι) := g.left a.1.1 a.1.2 + r - x a.2
  let R (a : (Fin N × ℤ) × ι) := g.right a.1.1 a.1.2 - r - x a.2
  obtain ⟨T, hT, h⟩ := representatives I L R
  refine ⟨T, by simpa [I] using hT, ?_⟩
  intro t
  obtain ⟨y, hy, same⟩ := h t
  refine ⟨y, hy, ?_⟩
  intro w i k hk
  unfold Mesh.score
  apply sum_congr rfl
  intro p hp
  have ha := same ((i, k), p) (mk_mem_product (mk_mem_product (mem_univ i) hk) hp)
  have move (z : ℝ) :
      (L ((i, k), p) ≤ z ∧ z ≤ R ((i, k), p)) ↔
      (g.left i k + r ≤ x p + z ∧ x p + z ≤ g.right i k - r) :=
    and_congr sub_le_iff_le_add' le_sub_iff_add_le'
  exact if_congr ((move t).symm.trans (ha.trans (move y))) rfl rfl

end FieldTarget.ShiftRank

#print axioms FieldTarget.ShiftRank.events
