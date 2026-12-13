import OrbitCrowd
import Mathlib.Algebra.Order.Chebyshev
import OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Round.Sampling

/-!
Many sample points can occupy a single cell. Cauchy-Schwarz charges the
energy by the number of points in the interval about its midpoint.
Positive trim still prevents an individual point from being charged in
different rows, even across different lifts.
-/

namespace FieldTarget.OrbitDenseEnergy

open Finset OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Round

/-- A second-moment bound with the maximal possible local multiplicity. -/
theorem budget {ι : Type*} {B δ θ U : ℝ} {N : ℕ} (g : Mesh B N) (P : Finset ι)
    (x w : ι → ℝ) (K : Finset ℤ) (u : Fin N → ℤ → ℝ)
    (hu : ∀ i, ∀ k ∈ K, 0 ≤ u i k) (hprob : ∀ i, ∑ k ∈ K, u i k ≤ 1)
    (hδ : 0 < δ) (hU : 0 < U)
    (hspace : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → 1 / U ≤ |x p - x q|) (t : ℝ) :
    ∑ i, ∑ k ∈ K, u i k * ((θ * g.score P x w δ i k t) ^ 2 / 2) ≤
      θ ^ 2 / 2 * ((2 * (B/N) * U + 1) * ∑ p ∈ P, (w p) ^ 2) := by
  classical
  let v (i : Fin N) (k : ℤ) (p : ι) :=
    if g.left i k + δ ≤ x p + t ∧ x p + t ≤ g.right i k - δ then w p else 0
  have active (i k p) (h : v i k p ≠ 0) :
      g.left i k + δ ≤ x p + t ∧ x p + t ≤ g.right i k - δ := by
    by_contra hn
    exact h (ite_eq_right hn)
  let C := 2 * (B/N) * U + 1
  have hB := g.period_pos
  have hC : 0 ≤ C := by unfold C; positivity
  have cell (i k) : g.score P x w δ i k t ^ 2 ≤ C * ∑ p ∈ P, v i k p ^ 2 := by
    let y := (g.left i k + g.right i k) / 2 - t
    let F := P.filter fun p => |x p - y| ≤ B / N
    have hcard : (F.card : ℝ) ≤ C :=
      OrbitCrowd.count (y := y) (δ := B / N) P x hU (by positivity) hspace
    have hsub : F ⊆ P := filter_subset _ _
    have he : ∑ p ∈ F, v i k p = g.score P x w δ i k t := by
      change ∑ p ∈ F, v i k p = ∑ p ∈ P, v i k p
      refine sum_subset hsub ?_
      intro p hp hnf
      by_contra hn
      obtain ⟨a,b⟩ := active i k p hn
      apply hnf
      refine mem_filter.mpr ⟨hp, abs_le.mpr ?_⟩
      unfold y
      constructor <;> linarith only [a,b,hδ,(g.length i k).2]
    rw [← he]
    refine (sq_sum_le_card_mul_sum_sq (s := F) (f := v i k)).trans ?_
    exact mul_le_mul hcard
      (sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => sq_nonneg _)
      (sum_nonneg fun _ _ => sq_nonneg _) hC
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
    _ ≤ θ ^ 2 / 2 * C * ∑ i, ∑ k ∈ K, ∑ p ∈ P, u i k * v i k p ^ 2 := by
      rw [mul_sum]
      apply sum_le_sum
      intro i _
      rw [mul_sum]
      apply sum_le_sum
      intro k hk
      rw [mul_pow, ← mul_sum]
      calc
        _ ≤ u i k * (θ ^ 2 * (C * ∑ p ∈ P, v i k p ^ 2) / 2) :=
          mul_le_mul_of_nonneg_left
            (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (cell i k) (sq_nonneg _))
              (by norm_num)) (hu i k hk)
        _ = _ := by ring
    _ = θ ^ 2 / 2 * C * ∑ p ∈ P, ∑ i, ∑ k ∈ K, u i k * v i k p ^ 2 := by
      congr 1
      rw [sum_comm (s := P)]
      exact sum_congr rfl fun i _ => sum_comm
    _ ≤ θ ^ 2 / 2 * C * ∑ p ∈ P, w p ^ 2 :=
      mul_le_mul_of_nonneg_left (sum_le_sum fun p _ => point p) (by positivity)
    _ = _ := mul_assoc _ _ _

end FieldTarget.OrbitDenseEnergy

#print axioms FieldTarget.OrbitDenseEnergy.budget
