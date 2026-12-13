import Mathlib

namespace FieldTarget.LiuStepFive

open Finset

/-- Orthogonality on the identity residue class, with an arbitrary finite complex weight. -/
theorem residue_one_weight_sum (q : ℕ) [NeZero q] (s : Finset ℕ) (w : ℕ → ℂ) :
    (q.totient : ℂ) * (∑ p ∈ s.filter (fun p : ℕ ↦ (p : ZMod q) = 1), w p) =
      ∑ χ : DirichletCharacter ℂ q, ∑ p ∈ s, χ (p : ZMod q) * w p := by
  classical
  rw [sum_comm, sum_filter, mul_sum]
  apply sum_congr rfl
  intro p _
  rw [← sum_mul, DirichletCharacter.sum_characters_eq]
  by_cases h : (p : ZMod q) = 1 <;> simp [h]

/-- The modulus-12 filter uses exactly the four Dirichlet character sums, even with signed weights. -/
theorem mod_twelve_weight_sum (s : Finset ℕ) (w : ℕ → ℂ) :
    4 * (∑ p ∈ s.filter (fun p ↦ p % 12 = 1), w p) =
      ∑ χ : DirichletCharacter ℂ 12, ∑ p ∈ s, χ (p : ZMod 12) * w p := by
  have hf : s.filter (fun p ↦ p % 12 = 1) = s.filter (fun p : ℕ ↦ (p : ZMod 12) = 1) := by
    ext p
    simp only [mem_filter]
    have he : ((p : ZMod 12) = 1) ↔ p % 12 = 1 := by
      change ((p : ZMod 12) = ((1 : ℕ) : ZMod 12)) ↔ _
      rw [ZMod.natCast_eq_natCast_iff]
      rfl
    rw [he]
  rw [hf]
  simpa only [show Nat.totient 12 = 4 from by decide, Nat.cast_ofNat] using
    residue_one_weight_sum 12 s w

end FieldTarget.LiuStepFive

#print axioms FieldTarget.LiuStepFive.residue_one_weight_sum
#print axioms FieldTarget.LiuStepFive.mod_twelve_weight_sum
