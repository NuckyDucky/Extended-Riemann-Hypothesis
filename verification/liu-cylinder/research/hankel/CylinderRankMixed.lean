import CylinderRankNewton

/-! Compare the original area criterion and the diagonal Gram tests
using the same Newton readings. This is finite interpolation and gives
no bound on the sizes of the interpolating coefficients. -/
noncomputable section
namespace FieldTarget.RankPaint
open Finset Newton
open scoped Classical Polynomial

variable (L : Type) [Field L] [NumberField L]

def combinedGram (V a : ℝ) (t : ℕ) (P : ℝ[X]) :=
  ∑ p ∈ primes V, (singles L p : ℝ) * energy (mix a t P p)

/-- The monomials recover precisely the earlier diagonal sums, scaled
by the factorials removed when changing coordinates. -/
theorem monomial_gram (V a : ℝ) {t : ℕ} (ht : 0 < t) (k : ℕ) :
    combinedGram L V a t (Polynomial.X^k) =
      ((order t k).factorial:ℝ)^2 * discreteGram L 0 ⌈Real.exp V⌉₊ a (order t k) := by
  rw [combinedGram,discreteGram,mul_sum]
  refine sum_congr rfl fun p _ => ?_
  have he : mix a t (Polynomial.X^k) p =
      ((order t k).factorial:ℝ) * reading a (order t k) p := by
    rw [mix_eval a ht,Polynomial.eval_pow,Polynomial.eval_X,restore a ht,mul_comm]
  rw [he,ite_eq_left p.property.pos,energy_eq,energy_eq]
  ring

def subsetPolynomial (S : Finset ℕ) (U V a : ℝ) (t : ℕ) :=
  recover a t (primes V) (kernel S U V)

theorem mixed_eq (S : Finset ℕ) (U V a : ℝ) {t : ℕ} (ht : 0 < t) :
    combinedGram L V a t (subsetPolynomial S U V a t) =
      ∑ p ∈ primes V, (singles L p : ℝ) * kernel S U V p := by
  refine sum_congr rfl fun p hp => ?_
  rw [subsetPolynomial,recovered_energy a ht _ (kernel_nonneg S U V) hp]

def Mixed (a : ℝ) (t : ℕ) : Prop :=
  ∀ κ : ℝ, 0 < κ → κ < 1/2 → ∃ δ > 0, ∀ U₀ : ℝ, ∃ U ≥ U₀, 0 ≤ U ∧
    ∀ S ⊆ cells U ((1+δ)*U), reference S U ((1+δ)*U) ≤ Real.exp (κ*U) +
      combinedGram L ((1+δ)*U) a t (subsetPolynomial S U ((1+δ)*U) a t)

theorem cofinal_iff_mixed [IsGalois ℚ L] (a : ℝ) {t : ℕ} (ht : 0 < t) :
    Cofinal L ↔ Mixed L a t := by
  rw [cofinal_iff_singles]
  simp only [WindowTest,Mixed,mixed_eq L _ _ _ _ ht]

theorem all_iff_mixed (a : ℝ) {t : ℕ} (ht : 0 < t) : AllWindows ↔
    ∀ (K : Type) [Field K] [NumberField K] [IsGalois ℚ K],
      (∃ ζ : K, IsPrimitiveRoot ζ 12) → (Discriminant23GaloisField →ₐ[ℚ] K) →
      Mixed K a t := by
  constructor <;> intro h K _ _ _ hζ ι
  · exact (cofinal_iff_mixed K a ht).mp (h K hζ ι)
  · exact (cofinal_iff_mixed K a ht).mpr (h K hζ ι)

/-- Every late subset weight that is positive somewhere on the prime
cutoff is outside the cone of the individual, untruncated energies.
At 2 its exact value is zero. -/
theorem no_positive_diagonal {S : Finset ℕ} {U V : ℝ}
    (hs : S ⊆ cells U V) (hu : 4 ≤ U) (hv : U ≤ V)
    {q : Nat.Primes} (hq : q ∈ primes V) (hpos : 0 < kernel S U V q)
    {ι : Type*} (s : Finset ι) (j : ι → ℕ) (a : ℝ) (c : ι → ℝ) (hc : ∀ i ∈ s, 0 ≤ c i) :
    ¬ ∀ p ∈ primes V, (∑ i ∈ s, c i * energy (reading a (j i) p)) = kernel S U V p := by
  intro h
  let p : Nat.Primes := ⟨2,Nat.prime_two⟩
  have hp : p ∈ primes V := by
    apply mem_through.mpr
    have hle : (p.val:ℝ) ≤ Real.exp V := by
      change (↑(2:ℕ):ℝ) ≤ Real.exp V
      push_cast
      linarith [Real.add_one_le_exp V]
    exact_mod_cast hle.trans (Nat.le_ceil (Real.exp V))
  have hz : kernel S U V p = 0 := no_prefix hs (M:=2) (by push_cast; linarith) (le_refl _)
  exact hpos.ne' ((h q hq).symm.trans (diagonal_zero s j a c hc p ((h p hp).trans hz) q))

end FieldTarget.RankPaint
open FieldTarget.RankPaint
#print axioms monomial_gram
#print axioms all_iff_mixed
#print axioms no_positive_diagonal
