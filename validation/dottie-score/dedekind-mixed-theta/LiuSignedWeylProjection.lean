import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Data.Finsupp.Weight
import Mathlib.Algebra.Module.Torsion.Free

/-! A signed diagonal source circle gives the ordinary degree on the
support of a prescribed Weyl harmonic. The source line projection
therefore kills every proper deletion and its compact target translates. -/
namespace SuperZetaResearch.LiuComparison

open Finset MvPolynomial

section Polynomial

variable {K ι S : Type*} [Field K]

/-- For a source index with positive oscillator sign use the inverse
rotation. The inverse source action then scales all its supported
variables by `q`. A negative sign uses the conjugate rule. -/
def signedWeylVariablePhase (q : Kˣ) (source : ι → S) (oscillatorSign : ι → Bool)
    (sourceSign : S → Bool) (i : ι) : Kˣ :=
  let t := if sourceSign (source i) then q⁻¹ else q
  if oscillatorSign i then t⁻¹ else t

theorem signed_weyl_variable_phase_of_support (q : Kˣ) (source : ι → S)
    (oscillatorSign : ι → Bool) (sourceSign : S → Bool) (i : ι)
    (h : oscillatorSign i = sourceSign (source i)) :
    signedWeylVariablePhase q source oscillatorSign sourceSign i = q := by
  rw [signedWeylVariablePhase, h]
  cases sourceSign (source i) <;> simp

/-- The action here omits the common vacuum character. -/
noncomputable def signedWeylRotation (q : Kˣ) (source : ι → S)
    (oscillatorSign : ι → Bool) (sourceSign : S → Bool) :
    MvPolynomial ι K →ₐ[K] MvPolynomial ι K :=
  aeval (fun i ↦ C (↑(signedWeylVariablePhase q source oscillatorSign sourceSign i) : K) * X i)

/-- The signed torus evaluates to total degree on monomials in the
one-sign-per-source support. -/
theorem signed_weyl_rotation_monomial (q : Kˣ) (source : ι → S)
    (oscillatorSign : ι → Bool) (sourceSign : S → Bool) (a : ι →₀ ℕ) (c : K)
    (h : ∀ i ∈ a.support, oscillatorSign i = sourceSign (source i)) :
    signedWeylRotation q source oscillatorSign sourceSign (monomial a c) =
      (q : K) ^ a.degree • monomial a c := by
  classical
  rw [signedWeylRotation, aeval_monomial, MvPolynomial.algebraMap_eq]
  have hProd :
      (a.prod fun i e ↦ (C (↑(signedWeylVariablePhase q source oscillatorSign sourceSign i) : K) * X i) ^ e) =
      a.prod (fun i e ↦ ((C (q : K) : MvPolynomial ι K) * X i) ^ e) := by
    apply Finset.prod_congr rfl
    intro i hi
    simp only [signed_weyl_variable_phase_of_support q source oscillatorSign sourceSign i (h i hi)]
  rw [hProd, MvPolynomial.monomial_eq]
  simp only [Finsupp.prod, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
    Finsupp.degree_apply, Algebra.smul_def, MvPolynomial.algebraMap_eq, map_pow]
  ac_rfl

variable {V : Type*} [AddCommGroup V] [Module K V]

/-- A proper deletion stays in the matched support and has strictly
lower degree. A source map of the original circle weight kills it. -/
theorem signed_weyl_project_proper_deletion (q : Kˣ) (source : ι → S)
    (oscillatorSign : ι → Bool) (sourceSign : S → Bool) (d : ℕ)
    (project : MvPolynomial ι K →ₗ[K] V)
    (hProject : ∀ P, project (signedWeylRotation q source oscillatorSign sourceSign P) =
      (q : K) ^ d • project P)
    (hSeparate : ∀ e < d, (q : K) ^ e ≠ (q : K) ^ d)
    (a b : ι →₀ ℕ) (c : K) (hDegree : a.degree = d) (hBelow : b ≤ a) (hNe : b ≠ a)
    (hSupport : ∀ i ∈ a.support, oscillatorSign i = sourceSign (source i)) :
    project (monomial b c) = 0 := by
  have hSupport' : ∀ i ∈ b.support, oscillatorSign i = sourceSign (source i) := by
    intro i hi
    apply hSupport i
    exact Finsupp.mem_support_iff.mpr
      (ne_of_gt (lt_of_lt_of_le (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)) (hBelow i)))
  have hDiff : a - b ≠ 0 := fun h ↦ hNe (hBelow.antisymm (tsub_eq_zero_iff_le.mp h))
  have hsum : b.degree + (a - b).degree = a.degree := by
    rw [← map_add, add_tsub_cancel_of_le hBelow]
  have hpos : 0 < (a - b).degree := by
    exact Nat.pos_of_ne_zero (fun h ↦ hDiff ((Finsupp.degree_eq_zero_iff _).mp h))
  have hlt : b.degree < d := by omega
  have hi := hProject (monomial b c)
  rw [signed_weyl_rotation_monomial q source oscillatorSign sourceSign b c hSupport', map_smul] at hi
  have hz : ((q : K) ^ b.degree - (q : K) ^ d) • project (monomial b c) = 0 := by
    rw [sub_smul, hi, sub_self]
  exact (smul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr (hSeparate _ hlt))

/-- All proper terms in a finite pure-jet correction disappear under
the line projection, with arbitrary coefficients on those terms. -/
theorem signed_weyl_project_pure_jet {T : Type*} (q : Kˣ) (source : ι → S)
    (oscillatorSign : ι → Bool) (sourceSign : S → Bool) (d : ℕ)
    (project : MvPolynomial ι K →ₗ[K] V)
    (hProject : ∀ P, project (signedWeylRotation q source oscillatorSign sourceSign P) =
      (q : K) ^ d • project P)
    (hSeparate : ∀ e < d, (q : K) ^ e ≠ (q : K) ^ d)
    (P : MvPolynomial ι K) (terms : Finset T) (a b : T → ι →₀ ℕ) (c : T → K)
    (hDegree : ∀ t ∈ terms, (a t).degree = d)
    (hBelow : ∀ t ∈ terms, b t ≤ a t ∧ b t ≠ a t)
    (hSupport : ∀ t ∈ terms, ∀ i ∈ (a t).support, oscillatorSign i = sourceSign (source i)) :
    project (P + ∑ t ∈ terms, monomial (b t) (c t)) = project P := by
  rw [map_add, map_sum, Finset.sum_eq_zero, add_zero]
  intro t ht
  exact signed_weyl_project_proper_deletion q source oscillatorSign sourceSign d project
    hProject hSeparate (a t) (b t) (c t) (hDegree t ht) (hBelow t ht).1 (hBelow t ht).2 (hSupport t ht)

end Polynomial

/-- Compact target translates commute with source projection. The same
equality holds for finite linear combinations of translated probes. -/
theorem source_project_target_span {K V W T : Type*} [Field K]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    (project : V →ₗ[K] W) (inAction : T → V →ₗ[K] V) (outAction : T → W →ₗ[K] W)
    (commutes : ∀ t v, project (inAction t v) = outAction t (project v))
    (terms : Finset T) (P : V) (lower : T → V) (c : T → K)
    (hLower : ∀ t ∈ terms, project (lower t) = 0) :
    project (∑ t ∈ terms, c t • inAction t (P + lower t)) =
      project (∑ t ∈ terms, c t • inAction t P) := by
  simp only [map_sum, map_smul, commutes, map_add]
  apply Finset.sum_congr rfl
  intro t ht
  simp [hLower t ht]

#print axioms signed_weyl_variable_phase_of_support
#print axioms signed_weyl_rotation_monomial
#print axioms signed_weyl_project_proper_deletion
#print axioms signed_weyl_project_pure_jet
#print axioms source_project_target_span

end SuperZetaResearch.LiuComparison
