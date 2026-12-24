import Mathlib

/-!
# The H-kernel bound by triangular injection (lemma (ii) of `numerics/sat_w3/STATUS.md`)

Our own proof (24 December 2026), Mathlib only, no OpenAI dependency.

For an upper-triangular `N`, a solution of `Wᵀ = W * N` is determined by its upper triangle
(diagonal included): if the upper entries vanish, so does `W`. Hence the solution space
injects into the functions on `{(i, j) | i ≤ j}`, so its dimension is at most `n(n+1)/2`.
Over an algebraically closed field every `N` is similar to an upper-triangular one, and
the solution dimension is a similarity invariant (`W ↦ Pᵀ W P`), which gives the bound
for every `N`.
-/

open Matrix

namespace HKernelTriangular

variable {F : Type*} [Field F] {n : ℕ}

/-- Lower entries of a solution vanish once its upper entries do (strong induction on the
column index of the lower entry). -/
theorem eq_zero_of_upper_eq_zero (N W : Matrix (Fin n) (Fin n) F)
    (hN : ∀ i j : Fin n, j < i → N i j = 0)
    (hW : Wᵀ = W * N)
    (hup : ∀ i j : Fin n, i ≤ j → W i j = 0) :
    W = 0 := by
  have key : ∀ c : ℕ, ∀ i j : Fin n, (i : ℕ) = c → i < j → W j i = 0 := by
    intro c
    induction c using Nat.strong_induction_on with
    | _ c ih =>
      intro i j hic hij
      have h := congrFun (congrFun hW i) j
      simp only [transpose_apply] at h
      rw [h, Matrix.mul_apply]
      apply Finset.sum_eq_zero
      intro k _
      by_cases hkj : j < k
      · rw [hN k j hkj, mul_zero]
      · by_cases hik : i ≤ k
        · rw [hup i k hik, zero_mul]
        · push_neg at hik
          have hk : (k : ℕ) < c := by
            have := Fin.lt_iff_val_lt_val.mp hik
            omega
          rw [ih k hk k i rfl hik, zero_mul]
  funext i j
  rcases le_or_gt i j with h | h
  · exact hup i j h
  · exact key j j i rfl h

/-- The solution space `{W | Wᵀ = W * N}`. -/
def solutions (N : Matrix (Fin n) (Fin n) F) : Submodule F (Matrix (Fin n) (Fin n) F) where
  carrier := {W | Wᵀ = W * N}
  add_mem' := by
    intro A B hA hB
    simp only [Set.mem_ofPred_eq] at *
    rw [transpose_add, hA, hB, add_mul]
  zero_mem' := by simp
  smul_mem' := by
    intro c A hA
    simp only [Set.mem_ofPred_eq] at *
    rw [transpose_smul, hA, smul_mul]

/-- Index set of the upper triangle, diagonal included. -/
abbrev Upper (n : ℕ) := {p : Fin n × Fin n // p.1 ≤ p.2}

/-- Read off the upper triangle. -/
def upperPart : Matrix (Fin n) (Fin n) F →ₗ[F] (Upper n → F) where
  toFun W p := W p.1.1 p.1.2
  map_add' A B := by funext p; rfl
  map_smul' c A := by funext p; rfl

theorem upperPart_injective (N : Matrix (Fin n) (Fin n) F)
    (hN : ∀ i j : Fin n, j < i → N i j = 0) :
    Function.Injective ((upperPart (F := F)).comp (solutions N).subtype) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro W hW
  apply Subtype.ext
  apply eq_zero_of_upper_eq_zero N W.1 hN W.2
  intro i j hij
  have := congrFun hW ⟨(i, j), hij⟩
  simpa [upperPart] using this

/-- **The bound**: for upper-triangular `N`, `dim {W | Wᵀ = W N} ≤ #{(i, j) | i ≤ j}`. -/
theorem finrank_solutions_le (N : Matrix (Fin n) (Fin n) F)
    (hN : ∀ i j : Fin n, j < i → N i j = 0) :
    Module.finrank F (solutions N) ≤ Fintype.card (Upper n) := by
  have h := LinearMap.finrank_le_finrank_of_injective (upperPart_injective N hN)
  simpa [Module.finrank_fintype_fun_eq_card] using h

end HKernelTriangular

#print axioms HKernelTriangular.eq_zero_of_upper_eq_zero
#print axioms HKernelTriangular.finrank_solutions_le
