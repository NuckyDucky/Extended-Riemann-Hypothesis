import HuDottieRightMatch
import HeckeStableChallenge
import DedekindZetaZeroFree.LFunctions.Dedekind.IdealNormSeries

/-!
Windows legacy consumer of the original HuDottieFiniteConditional source at
1fe4d2f87d7e52241fe37d0a9991a4f9cb9ca743, blob 594056d6ce35d6417a410e390b9ded679dddc5e0.
Only the module header and visibility marker are adapted. Original theorem
statements and proof bodies are unchanged. This is a conditional transfer,
not an instantiation of the accepted Hu proof.
-/

/-!
Narrow finite-certificate supplier. The original prime-value proof below is
retained from HeckeSevenEighthsTransfer at 388230f992d2b49255e26b648716bc497be9a781.
The coefficient comparison now uses the actual ideal norm Dirichlet series,
without requiring the broad ray-class transfer import closure. The Hu statement
is an explicit parameter until the separate proof-bearing instantiation.
-/

namespace FieldTarget

open Complex NumberField IsDedekindDomain UniqueFactorizationMonoid
open DedekindZetaZeroFree
open scoped Classical

noncomputable section

variable {K : Type} [Field K] [NumberField K]

private theorem hecke_trivial_primeValue (v : HeightOneSpectrum (𝓞 K)) :
    HeckeSevenEighths.primeValue (1 : HeckeSevenEighths.HeckeCharacter K) v = 1 := by
  obtain ⟨π, hπ⟩ := v.valuation_exists_uniformizer K
  have hVal : Valued.v (π : v.adicCompletion K) = WithZero.exp (-1 : ℤ) :=
    (HeightOneSpectrum.adicCompletion.valued_coe K v π).trans hπ
  have hπ₀ : (π : v.adicCompletion K) ≠ 0 :=
    (Valuation.ne_zero_iff _).mp (ne_of_eq_of_ne hVal WithZero.coe_ne_zero)
  have h : HeckeSevenEighths.IsUnramifiedAt (1 : HeckeSevenEighths.HeckeCharacter K) v ∧
      ∃ ϖ : (v.adicCompletion K)ˣ,
        Valued.v (ϖ : v.adicCompletion K) = WithZero.exp (-1 : ℤ) := by
    refine ⟨fun _ _ ↦ rfl, Units.mk0 π hπ₀, ?_⟩
    exact hVal
  rw [HeckeSevenEighths.primeValue, dite_eq_left h]
  exact Circle.coe_one

theorem hu_trivial_term_eq (s : ℂ) (I : Ideal (𝓞 K)) :
    HeckeSevenEighths.coeff (1 : HeckeSevenEighths.HeckeCharacter K) I *
      (Ideal.absNorm I : ℂ) ^ (-s) = Odlyzko.idealInverseNormPower K s I := by
  by_cases hI : I = ⊥
  · rw [HeckeSevenEighths.coeff, ite_eq_left hI, zero_mul,
      show I = 0 from hI, Odlyzko.idealInverseNormPower_zero]
  · have hCoeff :
        HeckeSevenEighths.coeff (1 : HeckeSevenEighths.HeckeCharacter K) I = 1 := by
      rw [HeckeSevenEighths.coeff, ite_eq_right hI]
      calc
        _ = ((normalizedFactors I).map fun _ ↦ (1 : ℂ)).prod := by
          congr 1
          apply Multiset.map_congr rfl
          intro P hP
          have hp : Prime P := prime_of_normalized_factor P hP
          rw [dite_eq_left (show P.IsPrime ∧ P ≠ ⊥ from
            ⟨Ideal.isPrime_of_prime hp, hp.ne_zero⟩)]
          exact hecke_trivial_primeValue _
        _ = 1 := Multiset.prod_map_one
    rw [hCoeff, one_mul, Odlyzko.idealInverseNormPower_of_ne_zero K s hI]

theorem mixedThetaContinuation_ne_zero_of_HuStatement
    (hHu : HeckeSevenEighths.heckeL_zeroFreeStatement)
    (K : Type) [Field K] [NumberField K] {w : ℂ}
    (hlo : 7 / 8 < w.re) (hhi : w.re < 1) : mixedThetaContinuation K w ≠ 0 := by
  obtain ⟨f, P, hP, hf, hPole, hSeries, hNonzero⟩ := hHu K 1
  have hMatch (z : ℂ) (hz : 1 < z.re) : f z = NumberField.dedekindZeta K z := by
    have h := (hSeries z hz).tsum_eq.symm
    simp_rw [hu_trivial_term_eq] at h
    exact h.trans (Odlyzko.hasSum_idealInverseNormPower K hz).tsum_eq
  rw [← eq_mixedThetaContinuation_of_right_match K hP.finite
    (fun p hp ↦ (hPole p hp).1) hf hMatch hhi]
  exact hNonzero w hlo (fun hp ↦ (ne_of_lt hhi) (hPole w hp).1)

end
end FieldTarget

#check @FieldTarget.hu_trivial_term_eq
#check @FieldTarget.mixedThetaContinuation_ne_zero_of_HuStatement
#print axioms FieldTarget.hu_trivial_term_eq
#print axioms FieldTarget.mixedThetaContinuation_ne_zero_of_HuStatement
