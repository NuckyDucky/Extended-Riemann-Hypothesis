import DeterminantCopies
import OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.FrobAPI
import OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale

/-! # A rank budget on a Frobenius band

Use the precise factor (p-1)/p² from the prime weight. A single real
rescaling suffices in the forward bound. Conversely, a strict inequality
has an integer precision and a matrix with the corresponding rank losses.
-/

namespace FieldTarget.PrimePairs.CylinderDet

open DeterminantBudget
open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
    {K : Type} [Field K] [NumberField K]

/-- This factor removes only the logarithm from a Frobenius prime weight. -/
def localFactor (g : Gal(K/ℚ)) (p : Nat.Primes) : ℝ :=
  mass g p * (((p.val : ℝ) - 1) / p.val ^ 2)

theorem localFactor_nonneg (g : Gal(K/ℚ)) (p : Nat.Primes) : 0 ≤ localFactor g p := by
  have hp : (1 : ℝ) ≤ p.val := by exact_mod_cast p.property.one_lt.le
  exact mul_nonneg (mass_nonneg _ _) (div_nonneg (sub_nonneg.mpr hp) (sq_nonneg _))

theorem localFactor_total (B : Band) (t : ℝ) (g : Gal(K/ℚ)) :
    total (B.primes t) (localFactor g) = B.weight t (primeWeight g) := by
  simp only [Band.weight, total, localFactor, primeWeight, dLog, mul_assoc]

theorem scaled_height (S : Finset Nat.Primes) (x : Nat.Primes → ℝ)
    (A : Matrix ι ι ℤ) (hA : A.det ≠ 0) (D : ℝ)
    (h : ∀ p ∈ S, D * x p ≤ loss A p) :
    D * total S x ≤ height A := by
  refine le_trans ?_ (bill_le_height S (loss A) A hA fun _ _ => le_rfl)
  rw [total, Finset.mul_sum, bill_eq]
  apply Finset.sum_le_sum
  intro p hp
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (h p hp)
    (Real.log_nonneg (by exact_mod_cast p.property.one_lt.le))

theorem band_height (B : Band) (t : ℝ) (g : Gal(K/ℚ))
    (A : Matrix ι ι ℤ) (hA : A.det ≠ 0) (D : ℝ)
    (h : ∀ p ∈ B.primes t, D * localFactor g p ≤ loss A p) :
    D * B.weight t (primeWeight g) ≤ height A := by
  rw [← localFactor_total]
  exact scaled_height _ _ A hA D h

theorem band_singular (B : Band) (t : ℝ) (g : Gal(K/ℚ))
    (A : Matrix ι ι ℤ) {D u : ℝ} (hD : 0 < D)
    (h : ∀ p ∈ B.primes t, D * localFactor g p ≤ loss A p)
    (hcheap : height A < D * u) (hexcess : u ≤ B.weight t (primeWeight g)) : A.det = 0 := by
  by_contra hA
  exact hcheap.not_ge ((mul_le_mul_of_nonneg_left hexcess hD.le).trans (band_height B t g A hA D h))

theorem band_rankPass_iff (B : Band) (t : ℝ) (g : Gal(K/ℚ)) {u : ℝ} :
    RankPass (B.primes t) (localFactor g) u ↔ B.weight t (primeWeight g) < u := by
  rw [rankPass_iff _ _ (fun p _ => localFactor_nonneg g p), localFactor_total]

/-- The unrounded formulation is equivalent as long as the price is strict. -/
theorem band_real_iff (B : Band) (t : ℝ) (g : Gal(K/ℚ)) {u : ℝ} :
    (∃ (D : ℝ) (I : Type) (_ : Fintype I) (_ : DecidableEq I) (A : Matrix I I ℤ),
      0 < D ∧ A.det ≠ 0 ∧ (∀ p ∈ B.primes t, D * localFactor g p ≤ loss A p) ∧
      height A < D * u) ↔ B.weight t (primeWeight g) < u := by
  constructor
  · rintro ⟨D,I,_,_,A,hD,hA,h,hb⟩
    exact lt_of_mul_lt_mul_left ((band_height B t g A hA D h).trans_lt hb) hD.le
  · intro h
    obtain ⟨n,I,_,_,A,hn,hA,he,hb⟩ := (band_rankPass_iff B t g).mpr h
    refine ⟨n,I,inferInstance,inferInstance,A,Nat.cast_pos.mpr hn,hA,?_,hb⟩
    exact fun p hp => (Nat.le_ceil _).trans (Nat.cast_le.mpr (he p hp))

end
end FieldTarget.PrimePairs.CylinderDet

#print axioms FieldTarget.PrimePairs.CylinderDet.localFactor_nonneg
#print axioms FieldTarget.PrimePairs.CylinderDet.localFactor_total
#print axioms FieldTarget.PrimePairs.CylinderDet.scaled_height
#print axioms FieldTarget.PrimePairs.CylinderDet.band_height
#print axioms FieldTarget.PrimePairs.CylinderDet.band_singular
#print axioms FieldTarget.PrimePairs.CylinderDet.band_rankPass_iff
#print axioms FieldTarget.PrimePairs.CylinderDet.band_real_iff
