import GreenTraffic
import RelativeMass
import AxisLayer

/-! Match the two cylinder classes to the actual place weights in degree
six, without an auxiliary congruence. The prime 23 is excluded. -/
noncomputable section
namespace GreenInsideLayer
open PrimeHorn PrimeHorn.AllRanks FieldTarget NumberField GreenTraffic
open FieldTarget.PrimePairs.RelativeSelector
open SuperZetaResearch.Discriminant23SplitMass
open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
open scoped Classical
open private discriminant23_not_dvd_discr from Discriminant23CubicRootTrace

local notation "F" => (discriminant23QuadraticSubfield : Type)
local notation "K" => Discriminant23GaloisField
def inc : F →+* K := algebraMap F K

theorem count : Fintype.card (Layer inc) = 2 := by
  have e := AxisLayer.degree inc
  rw [discriminant23QuadraticSubfield_finrank,discriminant23_galois_field_finrank] at e
  omega

def factor (p : Nat.Primes) : ℝ := ((p.val : ℝ)-1) / (p.val : ℝ)^2

theorem split (P : PlaceChoices) (p : Nat.Primes) (hp : p.val ≠ 23) :
    green P p.val / 2 * factor p = primeWeight (1 : Gal(K/ℚ)) p ∧
    turn P p.val / 2 * factor p = AxisLayer.mean inc p := by
  let : Algebra.IsQuadraticExtension ℚ F := ⟨discriminant23QuadraticSubfield_finrank⟩
  have hd := discriminant23_not_dvd_discr p.property hp
  have hm := layer_mass inc p hd.1 hd.2
  have h := relativeGoodPrimeScore_eq_twice_classLogWeight p.val
  rw [relativeGoodPrimeScore, ite_eq_left ⟨p.property,hd⟩,
    relativeDedekindPrimeScore_of_splitTower F K p.property hd.1 hd.2,
    discriminant23_galois_field_finrank,discriminant23QuadraticSubfield_finrank,
    ← signedPrimeCoefficient_mul_log P, signedPrimeCoefficient,ite_eq_left (show p.val.Prime ∧ p.val ≠ 23 from ⟨p.property,hp⟩)] at h
  have hlog := Real.log_pos (show 1 < (p.val : ℝ) by exact_mod_cast p.property.one_lt)
  rw [AxisLayer.mean,count]
  simp only [primeWeight,← Finset.sum_mul,mass_one,FieldTarget.PrimePairs.RelativeSelector.splits_iff]
  rw [hm]
  have tower := rationalPrimeSplitsCompletely_of_tower F K p.property hd.1 hd.2
  by_cases hk : rationalPrimeSplitsCompletely K p.val
  · have hs := tower hk
    simp only [hs,hk,ite_true] at h
    have ht : decodedPrimeTrace P p.val = 2 := by
      have e : (decodedPrimeTrace P p.val : ℝ) = 2 := by
        apply mul_right_cancel₀ hlog.ne'
        push_cast at h
        linarith only [h]
      exact_mod_cast e
    norm_num [hs,hk,ht,turn,green,greenStep,p.property,hp,factor,dLog]
    ring
  by_cases hs : rationalPrimeSplitsCompletely F p.val
  · simp only [hs,hk,ite_true,ite_false] at h
    have ht : decodedPrimeTrace P p.val = -1 := by
      have e : (decodedPrimeTrace P p.val : ℝ) = -1 := by
        apply mul_right_cancel₀ hlog.ne'
        push_cast at h
        linarith only [h]
      exact_mod_cast e
    norm_num [hs,hk,ht,turn,green,greenStep,p.property,hp,factor,dLog]
    ring
  · simp only [hs,ite_false] at h
    have ht : decodedPrimeTrace P p.val = 0 := by
      have e : (decodedPrimeTrace P p.val : ℝ) = 0 := by
        apply mul_right_cancel₀ hlog.ne'
        linarith only [h]
      exact_mod_cast e
    norm_num [hs,hk,ht,turn,green,greenStep,p.property,hp]

theorem signed (P : PlaceChoices) (p : Nat.Primes) (hp : p.val ≠ 23) :
    discriminant23PrimeLogWeight p.val * factor p =
      2 * (AxisLayer.mean inc p - primeWeight (1 : Gal(K/ℚ)) p) := by
  obtain ⟨hg,ht⟩ := split P p hp
  rw [classify P,← ht,← hg]
  ring

/-- Keep the same multiplier on each prime in both directions. -/
theorem weighted (P : PlaceChoices) (S : Finset Nat.Primes)
    (good : ∀ p ∈ S, p.val ≠ 23) (W : Nat.Primes → ℝ) :
    (∑ p ∈ S, discriminant23PrimeLogWeight p.val * factor p * W p) =
      2 * ((∑ p ∈ S, AxisLayer.mean inc p * W p) -
        ∑ p ∈ S, primeWeight (1 : Gal(K/ℚ)) p * W p) := by
  rw [← Finset.sum_sub_distrib,Finset.mul_sum]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [signed P p (good p hp)]
  ring

#print axioms weighted
#print axioms count
#print axioms split
#print axioms signed
end GreenInsideLayer
