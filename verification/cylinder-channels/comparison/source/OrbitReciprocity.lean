import FrobeniusConjugacy
import OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.DirichletAPI
import OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.FrobAPI
import OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.FrobExpansion
import OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Hecke
import OAI.NumberTheory.Transcendence.Arith.CFT.Reciprocity
import OAI.NumberTheory.Transcendence.Arith.CFT.Lower
import OAI.NumberTheory.Transcendence.Arith.Cyclo.Auxiliary
import OAI.NumberTheory.Transcendence.Arith.Prime.Chebotarev
import OAI.NumberTheory.Transcendence.Arith.Thesis.LTheory

/-!
# One direction of character matching suffices for the prime series

The norm assembly and residue computation adapt OpenAI math,
ExtendedRiemannHypothesis/LFunction/ClassFieldTheory.lean and
ExtendedRiemannHypothesis/Primes/FrobHecke.lean, revision
0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.
License in ../../external-comparison/original/lean/LICENSE.
Transport to an abstract field follows the project proof in PaintedTower.

Each cyclic Galois character needs a matching Hecke character. All
Euler comparisons and the normalization at the trivial character go
in this direction. The proof uses both norm inequalities, the
cyclotomic tests and Hecke L-function theory.
-/

namespace FieldTarget.OrbitReciprocity
open Finset Filter Module
open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
open OAI.NumberTheory.Transcendence.Arith
open scoped Classical

open OAI.NumberTheory.Transcendence.Arith.CFT in
/-- The direct construction of reciprocity from the two norm bounds. -/
theorem of_l_theory [Thesis.LTheory.{0}] : CFT.Reciprocity := by
  have := CycloAux.assemblyStep
  have := Descent.Counts.assemblyStep NormBound.assemblyStep UpperNorm.assemblyStep
  exact Reciprocity.assemblyStep

theorem reciprocity : CFT.Reciprocity := by
  have := Thesis.assemblyStepLTheory.{0}
  exact of_l_theory

/-- Expand the given element's mass in the dual of its cyclic subgroup. -/
theorem over_complex [CFT.Reciprocity]
    (K : IntermediateField ℚ ℂ) [NumberField K] [IsGalois ℚ K] : FrobAnalytic K := by
  intro g
  obtain ⟨L, hL, I, hI, χ, c, hmain, hexp⟩ := frobExpansion g
  let a := (finrank ℚ K : ℂ)⁻¹
  have h := (HasResidues.sum (t := univ)
    (fun i _ => (hecke_hasResidues (χ i)).mul (c i))).mul a
  refine ⟨_, h.congr_cofinite ?_, ?_, primeWeight_nonneg g, primeWeight_le g⟩
  · filter_upwards [hexp] with p hp
    simp only [primeWeight, Complex.ofReal_mul, ← mul_assoc, ← sum_mul, hp]
    have hd : (finrank ℚ K : ℂ) ≠ 0 := by exact_mod_cast finrank_pos.ne'
    rw [inv_mul_cancel₀ hd, one_mul]
  · intro s hs
    simp only [hecke_residue _ hs.ge]
    by_cases he : s = 1
    · simp [he, a, hmain]
    · simp [he]

/-- Restrict an embedding to its range and transfer place weights back. -/
theorem of_reciprocity [CFT.Reciprocity] (L : Type)
    [Field L] [NumberField L] [IsGalois ℚ L] : FrobAnalytic L := by
  let i : L →ₐ[ℚ] ℂ := IsAlgClosed.lift
  let K : IntermediateField ℚ ℂ := i.fieldRange
  let e : L ≃ₐ[ℚ] K := AlgEquiv.ofBijective i.rangeRestrict
    ⟨RingHom.injective _, AlgHom.rangeRestrict_surjective i⟩
  let : FiniteDimensional ℚ K := Module.Finite.of_surjective e.toLinearMap e.surjective
  let : NumberField K := NumberField.of_module_finite ℚ K
  let : IsGalois ℚ K := IsGalois.of_algEquiv e
  exact (PrimePairs.FrobeniusConjugacy.frobAnalytic_equiv e).mpr (over_complex K)

theorem analytic (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] : FrobAnalytic L := by
  have := reciprocity
  exact of_reciprocity L

end FieldTarget.OrbitReciprocity

#print axioms FieldTarget.OrbitReciprocity.of_l_theory
#print axioms FieldTarget.OrbitReciprocity.reciprocity
#print axioms FieldTarget.OrbitReciprocity.over_complex
#print axioms FieldTarget.OrbitReciprocity.of_reciprocity
#print axioms FieldTarget.OrbitReciprocity.analytic
