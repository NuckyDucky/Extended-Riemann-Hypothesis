import Mathlib

/-! A change of sign preserves every singular value in any complex
finite-dimensional compression. The cell operators can already include
the Gram factors associated to the chosen basis. -/
noncomputable section
namespace PrimeOrb.Window
open Module LinearMap Real
set_option maxHeartbeats 800000
variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ E]
  [FiniteDimensional ℂ F]

theorem sv_sign (T : E →ₗ[ℂ] F) :
    (-T).singularValues = T.singularValues := by
  have h : (-T).adjoint.comp (-T) = T.adjoint.comp T := by
    simp
  have same (A B : E →ₗ[ℂ] E) (a : A.IsSymmetric) (b : B.IsSymmetric) (e : A = B) :
      a.eigenvalues rfl = b.eigenvalues rfl := by
    subst B
    rfl
  have eq := same _ _ (-T).isSymmetric_adjoint_comp_self T.isSymmetric_adjoint_comp_self h
  unfold LinearMap.singularValues
  simp only [eq]

def first (P : Finset ℕ) (c : ℕ → ℝ) (cells : ℕ → E →ₗ[ℂ] F) : E →ₗ[ℂ] F :=
  ∑ p ∈ P, (c p * log p / √(p:ℝ)) • cells p

omit [FiniteDimensional ℂ E] [FiniteDimensional ℂ F] in
theorem first_sign {P : Finset ℕ} {c w : ℕ → ℝ} (cells : ℕ → E →ₗ[ℂ] F)
    (flip : ∀ p ∈ P, w p = -c p) :
    first P w cells = -first P c cells := by
  unfold first
  rw [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun p hp => by rw [flip p hp,neg_mul,neg_div,neg_smul]

theorem first_sv {P : Finset ℕ} {c w : ℕ → ℝ} (cells : ℕ → E →ₗ[ℂ] F)
    (flip : ∀ p ∈ P, w p = -c p) :
    (first P w cells).singularValues = (first P c cells).singularValues := by
  rw [first_sign cells flip,sv_sign]

omit [FiniteDimensional ℂ E] [FiniteDimensional ℂ F] in
theorem three_terms {P : Finset ℕ} {a c s : ℕ → ℝ} (cells : ℕ → E →ₗ[ℂ] F)
    (parts : ∀ p ∈ P, 6 * a p = 1 + s p - c p) :
    (6:ℝ) • first P a cells =
      first P (fun _ => 1) cells + first P s cells - first P c cells := by
  simp only [first,Finset.smul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro p hp
  rw [smul_smul,← add_smul,← sub_smul]
  congr 1
  rw [← mul_div_assoc,← mul_assoc,parts p hp]
  ring

#print axioms sv_sign
#print axioms first_sv
#print axioms three_terms
end PrimeOrb.Window
