import LiuNewtonPrimes
import DedekindRationalPrimeFibers
import LiuAverageSplit
import Mathlib.RingTheory.RamificationInertia.Basic

/-! The surviving arithmetic coefficient counts degree-one places over a
rational prime. For unramified Galois fields it is the original split mark
multiplied by the degree. -/
noncomputable section
namespace FieldTarget.Newton
open NumberField Ideal IsDedekindDomain DedekindZetaZeroFree.Odlyzko
open scoped Classical

variable (K : Type) [Field K] [NumberField K]

abbrev Fiber := Σ p : Nat.Primes, RationalPrimeFiber K p
def below (p : Nat.Primes) : Ideal ℤ := span {(p.val:ℤ)}

theorem below_ne (p : Nat.Primes) : below p ≠ ⊥ := by simp [below,p.property.ne_zero]
theorem below_max (p : Nat.Primes) : (below p).IsMaximal := by
  let _ : Fact p.val.Prime := ⟨p.property⟩
  exact Int.ideal_span_isMaximal_of_prime p.val

theorem fiber_over {p : Nat.Primes} (P : RationalPrimeFiber K p) :
    P.val.IsPrime ∧ P.val.LiesOver (below p) := by
  let _ := below_max p
  exact (mem_primesOverFinset_iff (below_ne p) (𝓞 K)).mp P.property

def degree (x : Fiber K) := x.2.val.inertiaDeg ℤ

theorem degree_pos (x : Fiber K) : 0 < degree K x := by
  let _ := (fiber_over K x.2).1
  exact x.2.val.inertiaDeg_pos ℤ

theorem norm_degree (x : Fiber K) :
    primeIdealNorm K (rationalPrimeFiberEquiv K x) = x.1.val ^ degree K x := by
  let _ : Fact x.1.val.Prime := ⟨x.1.property⟩
  let _ := (fiber_over K x.2).1
  let _ : x.2.val.LiesOver (span ({(x.1.val:ℤ)} : Set ℤ)) := (fiber_over K x.2).2
  exact (Ideal.pow_inertiaDeg x.1.val x.2.val).symm

theorem degree_sum (p : Nat.Primes) :
    (∑ P : RationalPrimeFiber K p, P.val.ramificationIdx ℤ * degree K ⟨p,P⟩) =
      Module.finrank ℚ K := by
  let _ := below_max p
  let e : RationalPrimeFiber K p ≃ (below p).primesOver (𝓞 K) :=
    Equiv.subtypeEquivRight (fun _ => mem_primesOverFinset_iff (below_ne p) (𝓞 K))
  let _ := Fintype.ofEquiv (RationalPrimeFiber K p) e
  rw [← RingOfIntegers.rank,← sum_ramification_inertia_eq_finrank (below p) (𝓞 K)]
  exact e.sum_comp (fun P => P.val.ramificationIdx ℤ * P.val.inertiaDeg ℤ)

theorem sum_degrees_le (p : Nat.Primes) :
    (∑ P : RationalPrimeFiber K p, (degree K ⟨p,P⟩:ℝ)) ≤ Module.finrank ℚ K := by
  rw [← degree_sum K p,Nat.cast_sum]
  refine Finset.sum_le_sum (fun P _ => ?_)
  let _ := (fiber_over K P).1
  exact_mod_cast Nat.le_mul_of_pos_left (degree K ⟨p,P⟩) (P.val.ramificationIdx_pos ℤ)

def singles (p : Nat.Primes) : ℕ :=
  ∑ P : RationalPrimeFiber K p, if degree K ⟨p,P⟩ = 1 then 1 else 0

theorem singles_le (p : Nat.Primes) : singles K p ≤ Module.finrank ℚ K := by
  rw [← degree_sum K p,singles]
  refine Finset.sum_le_sum (fun P _ => ?_)
  let _ := (fiber_over K P).1
  split_ifs with h
  · rw [h,mul_one]
    exact P.val.ramificationIdx_pos ℤ
  · exact Nat.zero_le _

section Galois
variable [IsGalois ℚ K]

local instance : MulSemiringAction Gal(K/ℚ) (𝓞 K) :=
  IsIntegralClosure.MulSemiringAction ℤ ℚ K (𝓞 K)
local instance : IsGaloisGroup Gal(K/ℚ) ℤ (𝓞 K) :=
  IsGaloisGroup.of_isFractionRing Gal(K/ℚ) ℤ (𝓞 K) ℚ K

theorem singles_split (p : Nat.Primes) (hd : ¬ (p.val:ℤ) ∣ discr K) :
    singles K p = if LiuPrime.Split K p then Module.finrank ℚ K else 0 := by
  let _ := below_max p
  have hf (P : RationalPrimeFiber K p) : LiuPrime.Split K p ↔ degree K ⟨p,P⟩ = 1 := by
    let _ := (fiber_over K P).1
    let _ := (fiber_over K P).2
    rw [LiuAverage.split_iff_inertia K p hd]
    change (below p).inertiaDegIn (𝓞 K) = 1 ↔ P.val.inertiaDeg ℤ = 1
    rw [Ideal.inertiaDegIn_eq_inertiaDeg (below p) P.val Gal(K/ℚ)]
  unfold singles
  split_ifs with hs
  · rw [← degree_sum K p]
    refine Finset.sum_congr rfl (fun P _ => ?_)
    let _ := (fiber_over K P).1
    let _ : P.val.LiesOver (Ideal.span ({(p.val:ℤ)} : Set ℤ)) := (fiber_over K P).2
    let _ : P.val.LiesOver (below p) := (fiber_over K P).2
    let _ : P.val.IsMaximal := Ideal.IsMaximal.of_liesOver_isMaximal P.val (below p)
    let _ : Algebra.IsUnramifiedAt ℤ P.val :=
      (NumberField.not_dvd_discr_iff_forall_liesOver K (𝓞 K)
        (Nat.prime_iff_prime_int.mp p.property)).mp hd P.val inferInstance inferInstance
    rw [ite_eq_left ((hf P).mp hs),(hf P).mp hs,Ideal.ramificationIdx_eq_one P.val ℤ,one_mul]
  · exact Finset.sum_eq_zero fun P _ => ite_eq_right (mt (hf P).mpr hs)

end Galois
end FieldTarget.Newton
end
#print axioms FieldTarget.Newton.singles_split
