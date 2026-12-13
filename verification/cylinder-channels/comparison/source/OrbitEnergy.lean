import OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Round.Sampling

/-!
Each trimmed lifted cell sees at most one point. In the other direction,
each point can appear in at most one row of the mesh, even when the lifts
differ. This lets us charge second moments directly to the sample weights.
-/

namespace FieldTarget.OrbitEnergy

open Finset OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Round

private theorem square_of_sparse {ι : Type*} (P : Finset ι) (v : ι → ℝ)
    (h : ∀ p ∈ P, v p ≠ 0 → ∀ q ∈ P, v q ≠ 0 → p = q) :
    (∑ p ∈ P, v p) ^ 2 = ∑ p ∈ P, v p ^ 2 := by
  classical
  by_cases ha : ∃ p ∈ P, v p ≠ 0
  · obtain ⟨p, hp, hv⟩ := ha
    have hz (q) (hq : q ∈ P) (hne : q ≠ p) : v q = 0 :=
      Classical.byContradiction fun hqv => hne (h q hq hqv p hp hv)
    rw [sum_eq_single_of_mem p hp hz]
    symm
    apply sum_eq_single_of_mem p hp
    intro q hq hne
    simp [hz q hq hne]
  · have hz (p) (hp : p ∈ P) : v p = 0 :=
      Classical.byContradiction fun hv => ha ⟨p, hp, hv⟩
    have he : ∑ p ∈ P, v p ^ 2 = 0 := by
      apply sum_eq_zero
      intro p hp
      simp [hz p hp]
    rw [sum_eq_zero hz, he]
    norm_num

/-- The choice-weighted second moment is controlled by the total sample
energy, with no sign restriction on the weights or the tilt. -/
theorem budget {ι : Type*} {B δ θ : ℝ} {N : ℕ} (g : Mesh B N) (P : Finset ι)
    (x w : ι → ℝ) (K : Finset ℤ) (u : Fin N → ℤ → ℝ)
    (hu : ∀ i, ∀ k ∈ K, 0 ≤ u i k) (hprob : ∀ i, ∑ k ∈ K, u i k ≤ 1)
    (hδ : 0 < δ)
    (hspace : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → 2 * (B / N) < |x p - x q|) (t : ℝ) :
    ∑ i, ∑ k ∈ K, u i k * ((θ * g.score P x w δ i k t) ^ 2 / 2) ≤
      θ ^ 2 / 2 * ∑ p ∈ P, (w p) ^ 2 := by
  classical
  let v (i : Fin N) (k : ℤ) (p : ι) :=
    if g.left i k + δ ≤ x p + t ∧ x p + t ≤ g.right i k - δ then w p else 0
  have active (i k p) (h : v i k p ≠ 0) :
      g.left i k + δ ≤ x p + t ∧ x p + t ≤ g.right i k - δ := by
    by_contra hn
    exact h (ite_eq_right hn)
  have cell (i k) : g.score P x w δ i k t ^ 2 = ∑ p ∈ P, v i k p ^ 2 := by
    apply square_of_sparse P (v i k)
    intro p hp h₁ q hq h₂
    by_contra hne
    obtain ⟨a,b⟩ := active i k p h₁
    obtain ⟨c,d⟩ := active i k q h₂
    apply (hspace p hp q hq hne).not_ge
    exact abs_le.mpr (by constructor <;> linarith only [a,b,c,d,hδ,(g.length i k).2])
  have point (p : ι) : ∑ i, ∑ k ∈ K, u i k * v i k p ^ 2 ≤ w p ^ 2 := by
    by_cases h : ∃ i, ∃ k ∈ K, v i k p ≠ 0
    · obtain ⟨i, k, _, hv⟩ := h
      obtain ⟨a,b⟩ := active i k p hv
      rw [sum_eq_single_of_mem i (mem_univ i)]
      · calc
          _ ≤ ∑ l ∈ K, u i l * w p ^ 2 := by
            apply sum_le_sum
            intro l hl
            apply mul_le_mul_of_nonneg_left _ (hu i l hl)
            unfold v
            split
            · exact le_rfl
            · simpa using sq_nonneg (w p)
          _ ≤ w p ^ 2 := by
            rw [← sum_mul]
            simpa using mul_le_mul_of_nonneg_right (hprob i) (sq_nonneg (w p))
      · intro j _ hji
        apply sum_eq_zero
        intro l _
        have hz : v j l p = 0 := by
          by_contra hn
          obtain ⟨c,d⟩ := active j l p hn
          rcases g.separated hji l k with e | e <;> linarith only [a,b,c,d,e,hδ]
        simp [hz]
    · have hz (i : Fin N) (k : ℤ) (hk : k ∈ K) : v i k p = 0 := by
        by_contra hn
        exact h ⟨i,k,hk,hn⟩
      calc
        (∑ i, ∑ k ∈ K, u i k * v i k p ^ 2) = 0 := by
          apply sum_eq_zero
          intro i _
          apply sum_eq_zero
          intro k hk
          simp [hz i k hk]
        _ ≤ _ := sq_nonneg _
  calc
    _ = θ ^ 2 / 2 * ∑ i, ∑ k ∈ K, ∑ p ∈ P, u i k * v i k p ^ 2 := by
      rw [mul_sum]
      apply sum_congr rfl
      intro i _
      rw [mul_sum]
      apply sum_congr rfl
      intro k _
      rw [mul_pow, cell, ← mul_sum]
      ring
    _ = θ ^ 2 / 2 * ∑ p ∈ P, ∑ i, ∑ k ∈ K, u i k * v i k p ^ 2 := by
      congr 1
      rw [sum_comm (s := P)]
      exact sum_congr rfl fun i _ => sum_comm
    _ ≤ _ := mul_le_mul_of_nonneg_left (sum_le_sum fun p _ => point p) (by positivity)

end FieldTarget.OrbitEnergy

#print axioms FieldTarget.OrbitEnergy.budget
