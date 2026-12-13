import FrobeniusTurns
import OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.FrobAPI
import OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.FrobRestrict
import OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.FrobZeta
import OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Zeta
import OAI.NumberTheory.Transcendence.Arith.Thesis.LTheory

/-!
# Degree-one prime series for the two turns

The coefficient pushdown adapts Primes/FrobZeta.lean from OpenAI math,
revision 0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.
The analytic inputs are the degree-one zeta series and its boundary
normalization at the trivial character. The equality of the two turns
recovers an individual weight from the difference of normalized series.
-/
namespace FieldTarget.OrbitAnalyticTurn
open Filter NumberField MinimalCompositum PrimePairs
open RelativeSelector FrobeniusTurns
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
open OAI.NumberTheory.Transcendence.Arith
open scoped Classical

variable {k K : Type} [Field k] [NumberField k] [Field K] [NumberField K]
  [IsGalois ℚ K] {f F : ℂ → ℂ}

/-- Boundary normalization for the negative order per degree. -/
theorem boundary (hF : IsContinuation k F) (z : ℂ) (hz : z.re = 1) :
    -orderPerDegree k F z = if z = 1 then 1 / (Module.finrank ℚ k : ℂ) else 0 := by
  have := Thesis.assemblyStepLTheory.{0}
  rw [orderPerDegree,hF.meromorphicZeta_eq_L,← neg_div,
    hecke_residue (1 : CFT.Hecke k) hz.ge]
  by_cases he : z = 1 <;> simp [he]

/-- Reverse the fixed-subfield calculation at the coefficient level.
No analytic hypothesis on individual Frobenius elements is used. -/
theorem fixed [Fintype Gal(K/ℚ)] (i : k →+* K) (hF : IsContinuation k F) :
    HasResidues
      (fun p => ∑ g : Gal(K/ℚ), if ∀ x, g (i x) = i x then (primeWeight g p : ℂ) else 0)
      (fun z => -orderPerDegree k F z) := by
  let C (g : Gal(K/ℚ)) : ℂ := if ∀ x, g (i x) = i x then 1 else 0
  have hsum := eventually_sum_ones i C (fun _ => 1)
    (Eventually.of_forall fun _ v _ g hg => by simp only [C, hg.fixes_iff i])
  have hd : (Module.finrank ℚ k : ℂ) ≠ 0 := by exact_mod_cast Module.finrank_pos.ne'
  have h := (zeta_hasResidues hF).mul (Module.finrank ℚ k : ℂ)⁻¹
  have he : (fun z => (Module.finrank ℚ k : ℂ)⁻¹ *
      -((meromorphicOrderAt (meromorphicZeta F) z).untop₀ : ℂ)) =
      (fun z => -orderPerDegree k F z) := by
    funext z
    unfold orderPerDegree
    ring
  rw [he] at h
  apply h.congr_cofinite
  filter_upwards [hsum] with p hp
  simp only [Finset.sum_const,nsmul_eq_mul,mul_one] at hp
  rw [hp,← mul_assoc,← mul_assoc,inv_mul_cancel₀ hd,one_mul,Finset.sum_mul]
  refine Finset.sum_congr rfl fun g _ => ?_
  by_cases hfix : ∀ x, g (i x) = i x <;> simp [C,hfix,primeWeight]

/-- Identity Frobenius in any Galois number field. -/
theorem identity (hf : IsContinuation K f) :
    PrimeAnalytic (primeWeight (1 : Gal(K/ℚ))) (fun z => -orderPerDegree K f z)
      (Module.finrank ℚ K) := by
  let := Fintype.ofFinite Gal(K/ℚ)
  refine ⟨(fixed (RingHom.id K) hf).congr_cofinite ?_,boundary hf,
    primeWeight_nonneg _,primeWeight_le _⟩
  exact Eventually.of_forall fun p => residue_full_field (K := K) (fun g => primeWeight g p)

/-- Summing the nonidentity weights in a relative layer gives the
difference in the two normalized orders, for every embedding. -/
theorem layer (i : k →+* K) [Fintype (Layer i)] (hf : IsContinuation K f)
    (hF : IsContinuation k F) :
    HasResidues (fun p => ∑ g : Layer i, (primeWeight g.val p : ℂ))
      (fun z => orderPerDegree K f z - orderPerDegree k F z) := by
  let := Fintype.ofFinite Gal(K/ℚ)
  have h := (fixed i hF).add ((identity hf).hasResidues.mul (-1))
  have he : (fun z => -orderPerDegree k F z + -1 * -orderPerDegree K f z) =
      (fun z => orderPerDegree K f z - orderPerDegree k F z) := by
    funext z
    ring
  rw [he] at h
  apply h.congr_cofinite
  apply Eventually.of_forall
  intro p
  let T := Finset.univ.filter (fun g : Gal(K/ℚ) => ∀ x, g (i x) = i x)
  have hs : ∑ g ∈ T.erase 1, (primeWeight g p : ℂ) =
      ∑ g : Layer i, (primeWeight g.val p : ℂ) :=
    Finset.sum_subtype (p := fun g => (∀ x, g (i x) = i x) ∧ g ≠ 1)
      (T.erase 1) (by simp [T,and_comm]) (fun g => (primeWeight g p : ℂ))
  dsimp only
  rw [← Finset.sum_filter, ← Finset.add_sum_erase T _ (show (1 : Gal(K/ℚ)) ∈ T by simp [T]),
    hs]
  ring

/-- Either turn has half the relative order residue and the correct 1/24 pole. -/
theorem turn (g : Turn) (hf : IsContinuation Upper f) (hF : IsContinuation CommutatorField F) :
    PrimeAnalytic (primeWeight g.val)
      (fun z => (orderPerDegree Upper f z - orderPerDegree CommutatorField F z) / 2)
      (Module.finrank ℚ Upper) := by
  let := Fintype.ofFinite Turn
  refine ⟨?_,?_,primeWeight_nonneg _,primeWeight_le _⟩
  · have h := (layer lowerInclusion hf hF).mul (1/2)
    have he : (fun z => 1/2 * (orderPerDegree Upper f z - orderPerDegree CommutatorField F z)) =
        (fun z => (orderPerDegree Upper f z - orderPerDegree CommutatorField F z)/2) := by
      funext z
      ring
    rw [he] at h
    apply h.congr_cofinite
    apply Eventually.of_forall
    intro p
    dsimp only
    rw [turn_sum g (fun j => (primeWeight j p : ℂ)),turn_primeWeight_inv g]
    ring
  · intro z hz
    have hd : Module.finrank ℚ CommutatorField = 8 :=
      commutatorEquiv.toLinearEquiv.finrank_eq.trans lower_finrank
    have h₁ := boundary hf z hz
    have h₂ := boundary hF z hz
    rw [upper_finrank] at h₁ ⊢
    rw [hd] at h₂
    by_cases he : z = 1
    · rw [ite_eq_left he] at h₁ h₂ ⊢
      push_cast at h₁ h₂ ⊢
      linear_combination -h₁ / 2 + h₂ / 2
    · rw [ite_eq_right he] at h₁ h₂ ⊢
      linear_combination -h₁ / 2 + h₂ / 2

end FieldTarget.OrbitAnalyticTurn

#print axioms FieldTarget.OrbitAnalyticTurn.boundary
#print axioms FieldTarget.OrbitAnalyticTurn.fixed
#print axioms FieldTarget.OrbitAnalyticTurn.identity
#print axioms FieldTarget.OrbitAnalyticTurn.layer
#print axioms FieldTarget.OrbitAnalyticTurn.turn
