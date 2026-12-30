import Mathlib

/-! A change of base acts linearly on precomputed powers. The requested
exponent selects an output coordinate, including in factorial normalization. -/
noncomputable section
namespace GreenMoments
open Finset

def v (N : ℕ) (x : ℂ) : Fin N → ℂ := fun r => x ^ r.val

/-- Extension by zero. In the Pascal sum every index lies inside the vector. -/
def get {N : ℕ} (u : Fin N → ℂ) (j : ℕ) : ℂ :=
  if hj : j < N then u ⟨j, hj⟩ else 0

def pascal (N : ℕ) (h : ℂ) : (Fin N → ℂ) →ₗ[ℂ] (Fin N → ℂ) where
  toFun u r := ∑ j ∈ range (r.val + 1),
    get u j * h ^ (r.val - j) * (r.val.choose j : ℂ)
  map_add' u w := by
    funext r
    rw [Pi.add_apply, ← sum_add_distrib]
    refine sum_congr rfl fun j hj => ?_
    have hN := lt_of_le_of_lt (Nat.le_of_lt_succ (mem_range.mp hj)) r.isLt
    simp only [get, dite_eq_left hN, Pi.add_apply, add_mul]
  map_smul' c u := by
    funext r
    simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, mul_sum]
    refine sum_congr rfl fun j hj => ?_
    have hN := lt_of_le_of_lt (Nat.le_of_lt_succ (mem_range.mp hj)) r.isLt
    simp only [get, dite_eq_left hN, Pi.smul_apply, smul_eq_mul, mul_assoc]

theorem translate (N : ℕ) (x h : ℂ) : pascal N h (v N x) = v N (x + h) := by
  funext r
  change (∑ j ∈ range (r.val + 1), get (v N x) j * h ^ (r.val - j) *
    (r.val.choose j : ℂ)) = (x + h) ^ r.val
  rw [add_pow]
  refine sum_congr rfl fun j hj => ?_
  have hN := lt_of_le_of_lt (Nat.le_of_lt_succ (mem_range.mp hj)) r.isLt
  simp only [get, dite_eq_left hN, v]

theorem tandem {N k : ℕ} (x h : ℂ) (hk : k + 1 < N) :
    pascal N h (v N x) ⟨k + 1, hk⟩ = (x + h) ^ (k + 1) := by
  rw [translate]
  rfl

/-- Pass to exponential generating function coefficients. -/
def normalize (N : ℕ) : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ) where
  toFun u r := u r / (r.val.factorial : ℂ)
  invFun u r := u r * (r.val.factorial : ℂ)
  left_inv u := by
    funext r
    exact div_mul_cancel₀ _ (by exact_mod_cast r.val.factorial_ne_zero)
  right_inv u := by
    funext r
    exact mul_div_cancel_right₀ _ (by exact_mod_cast r.val.factorial_ne_zero)
  map_add' u w := by funext r; exact add_div _ _ _
  map_smul' c u := by
    funext r
    simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, mul_div_assoc]

def dividedPascal (N : ℕ) (h : ℂ) : (Fin N → ℂ) →ₗ[ℂ] (Fin N → ℂ) :=
  (normalize N).toLinearMap.comp ((pascal N h).comp (normalize N).symm.toLinearMap)

theorem divided_tandem {N k : ℕ} (x h : ℂ) (hk : k + 1 < N) :
    dividedPascal N h (normalize N (v N x)) ⟨k + 1, hk⟩ =
      (x + h) ^ (k + 1) / ((k + 1).factorial : ℂ) := by
  simp only [dividedPascal, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    LinearEquiv.symm_apply_apply, translate]
  rfl

#print axioms translate
#print axioms tandem
#print axioms divided_tandem
end GreenMoments
