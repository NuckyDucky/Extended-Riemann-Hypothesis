import CylinderRankData
import LiuNewtonGram

/-! The cardinality definition in the historical cylinder and Liu's local
condition agree at every prime. There is no Galois or discriminant
restriction on this change of notation. -/
noncomputable section
namespace FieldTarget.RankPaint
open Ideal IsDedekindDomain NumberField Newton Finset
open scoped Classical

variable (K : Type) [Field K] [NumberField K]

theorem old_split_iff (p : Nat.Primes) :
    rationalPrimeSplitsCompletely K p.val ↔ LiuPrime.Split K p := by
  let _ := below_max p
  have card : (∑ _P : RationalPrimeFiber K p, (1:ℕ)) =
      ((below p).primesOver (𝓞 K)).ncard := by
    rw [← coe_primesOverFinset (below_ne p) (𝓞 K), Set.ncard_coe_finset]
    simp [RationalPrimeFiber,below]
  have le (P : RationalPrimeFiber K p) (_ : P ∈ Finset.univ) :
      1 ≤ P.val.ramificationIdx ℤ * degree K ⟨p,P⟩ := by
    let _ := (fiber_over K P).1
    exact Nat.mul_pos (P.val.ramificationIdx_pos ℤ) (degree_pos K ⟨p,P⟩)
  change ((below p).primesOver (𝓞 K)).ncard = Module.finrank ℚ K ↔ _
  rw [← card,← degree_sum K p,sum_eq_sum_iff_of_le le]
  constructor
  · intro h v hv
    have hv' : v.asIdeal.LiesOver (below p) := by
      refine ⟨?_⟩
      unfold below
      rw [← hv]
      simp
    let P : RationalPrimeFiber K p :=
      ⟨v.asIdeal,(mem_primesOverFinset_iff (below_ne p) (𝓞 K)).mpr ⟨v.isPrime,hv'⟩⟩
    exact (h P (mem_univ _)).symm
  · intro h P _
    let _ := (fiber_over K P).2
    let v : HeightOneSpectrum (𝓞 K) :=
      ⟨P.val,(fiber_over K P).1,Ideal.ne_bot_of_liesOver_of_ne_bot (below_ne p) P.val⟩
    have hv : Ideal.absNorm (v.asIdeal.under ℤ) = p.val := by
      change Ideal.absNorm (P.val.under ℤ) = p.val
      rw [← (Ideal.liesOver_iff P.val (below p)).mp (fiber_over K P).2]
      simp [below]
    exact (h v hv).symm

theorem old_singles [IsGalois ℚ K] (p : Nat.Primes) (hd : ¬ (p.val:ℤ) ∣ discr K) :
    singles K p = if rationalPrimeSplitsCompletely K p.val then Module.finrank ℚ K else 0 := by
  rw [singles_split K p hd,old_split_iff]

end FieldTarget.RankPaint
open FieldTarget.RankPaint
#print axioms old_split_iff
#print axioms old_singles
