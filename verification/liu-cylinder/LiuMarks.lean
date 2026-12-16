import LiuCancellation
import CylinderWire
import RelativeTurnMass

/-! The two readings in the Liu discrepancy, using the existing degree-24 cylinder.
All finite weights are allowed. The good-prime comparison uses p > 23. -/
noncomputable section
namespace FieldTarget.LiuMarks
open NumberField PrimeHorn PrimePairs PrimePairs.ClassReadout MinimalCompositum
open CylinderBand CylinderBand.Twelve Matrix Finset
open scoped Classical
local instance (priority := 5000) (n : ℕ) : DecidableEq (Fin n) := instDecidableEqFin n

def idslot : Idx := (0,0)

def pack (P : Finset Nat.Primes) (tag : Nat.Primes → Idx) (a : Nat.Primes → ℝ)
    (k : Idx) : ℝ := ∑ p ∈ P, a p * M (tag p) k

theorem total (P : Finset Nat.Primes) (tag : Nat.Primes → Idx) (a : Nat.Primes → ℝ) :
    pack P tag a idslot = LiuDifference.total P a := by
  have unit (j : Idx) : M j idslot = 1 := by
    rcases j with ⟨r,t⟩
    fin_cases r <;> fin_cases t <;> norm_num [M,Q,A,idslot, Matrix.kroneckerMap_apply]
  simp only [pack, unit, mul_one, LiuDifference.total]

theorem read (P : Finset Nat.Primes) (tag : Nat.Primes → Idx) (a : Nat.Primes → ℝ)
    (i : Idx) :
    CylinderWire.dual i ⬝ᵥ pack P tag a = ∑ p ∈ P, if i = tag p then a p else 0 := by
  unfold dotProduct pack
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  calc
    _ = a p * (CylinderWire.dual i ⬝ᵥ M (tag p)) := by
      rw [dotProduct, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    _ = _ := by rw [CylinderWire.pair]; split <;> simp

def mark (P : PlaceChoices) (p : Nat.Primes) := ix (paintAt P p.val)

theorem label (P : PlaceChoices) (p : Nat.Primes) :
    idslot = mark P p ↔ p.val % 12 = 1 ∧ signedPrimeCoefficient P p.val = -2 := by
  simp only [idslot,mark,ix,paintAt,Prod.mk.injEq,res,kindAt]
  by_cases h : p.val % 12 = 1
  · by_cases k : signedPrimeCoefficient P p.val = -2
    · simp [h,k,Twelve.col]
    · by_cases l : signedPrimeCoefficient P p.val = 0 <;> simp [h,k,l,Twelve.col]
  · by_cases t : p.val % 12 = 5 <;> by_cases u : p.val % 12 = 7 <;>
      norm_num [h,t,u]

/-- The identity mark is exactly the complete splitting predicate in the actual upper field. -/
theorem split (P : PlaceChoices) (p : Nat.Primes) (hp : 23 < p.val) :
    idslot = mark P p ↔ LiuPrime.Split Upper p := by
  rw [label,← LiuCylinder.split_iff,RelativeSelector.splits_iff]
  have hg := TurnReading.good p.property hp
  by_cases hm : p.val % 12 = 1
  · have h : weight CommutatorField Upper p.val =
        8 * signedPrimeCoefficient P p.val * Real.log p.val :=
      (weight_eq_good _ _ hg).trans (relativeGoodPrimeScore_eq_eight_signedPrimeCoefficient P p.property hm)
    have hd : Module.finrank ℚ CommutatorField = 8 :=
      commutatorEquiv.toLinearEquiv.finrank_eq.trans lower_finrank
    rw [weight, degreeMark, degreeMark, hd, upper_finrank] at h
    have hc := mul_right_cancel₀ (Real.log_pos (show 1 < (p.val : ℝ) from
      by exact_mod_cast p.property.one_lt)).ne' h
    by_cases hU : rationalPrimeSplitsCompletely Upper p.val
    · have hL := rationalPrimeSplitsCompletely_of_tower CommutatorField Upper p.property hg.2.1 hg.2.2 hU
      norm_num [hL,hU] at hc
      exact iff_of_true ⟨hm,by linarith⟩ hU
    · refine iff_of_false ?_ hU
      intro hh
      by_cases hL : rationalPrimeSplitsCompletely CommutatorField p.val <;>
        norm_num [hL,hU,hh.2] at hc
  · exact iff_of_false (fun h => hm h.1) (nonsplit_off_mod_twelve hg hm).2

theorem split_read (P : PlaceChoices) (S : Finset Nat.Primes) (a : Nat.Primes → ℝ)
    (good : ∀ p ∈ S, 23 < p.val) :
    CylinderWire.dual idslot ⬝ᵥ pack S (mark P) a = LiuDifference.splitMass Upper S a := by
  rw [read,LiuDifference.splitMass]
  exact Finset.sum_congr rfl fun p hp => if_congr (split P p (good p hp)) rfl rfl

def test (v : Idx → ℝ) :=
  (v idslot - 1) - LiuPrime.theta * (CylinderWire.dual idslot ⬝ᵥ v - 1/24)

theorem score_eq (P : PlaceChoices) (S : Finset Nat.Primes) (a : Nat.Primes → ℝ)
    (good : ∀ p ∈ S, 23 < p.val) :
    test (pack S (mark P) a) = LiuDifference.discrepancy Upper S a := by
  rw [test,total,split_read P S a good,LiuDifference.discrepancy,upper_finrank]
  norm_num

theorem turn_relation (P : PlaceChoices) (m : ℕ) :
    2 * turnMass P m = 3 * abelianSplit P m - identityMass P m := by
  obtain ⟨u,v⟩ := restrictedScore_turn_identity P m
  linarith

/-- Three quaternion sums give both inputs to the discrepancy. -/
def quaternionTest (P : PlaceChoices) (F : Finset ℕ) (b : ℕ → ℝ) : ℝ :=
  let c := signedPrimeCoefficient P
  let U := packet F b
  let V := packet F (fun p => b p * ClassReadout.parity (c p))
  let W := packet F (fun p => b p * c p)
  (U.re - 1) - LiuPrime.theta * ((project 1 U + project 1 V - 2*project 1 W)/6 - 1/24)

theorem packet_re (F : Finset ℕ) (b : ℕ → ℝ) :
    (packet F b).re = ∑ p ∈ F, b p := by
  induction F using Finset.induction_on with
  | empty => simp [packet]
  | @insert p F hp ih =>
    rw [packet,Finset.sum_insert hp,Finset.sum_insert hp]
    exact congrArg (b p + ·) ih

theorem unit_of_large (p : Nat.Primes) (hp : 23 < p.val) : unit12 p.val := by
  have h2 : ¬ 2 ∣ p.val := fun hd => by
    have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 2) p.property).mp hd
    omega
  have h3 : ¬ 3 ∣ p.val := fun hd => by
    have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) p.property).mp hd
    omega
  unfold unit12
  omega

theorem quaternion_matrix (P : PlaceChoices) (S : Finset Nat.Primes) (b : ℕ → ℝ)
    (good : ∀ p ∈ S, 23 < p.val) :
    quaternionTest P (S.image (fun p : Nat.Primes => p.val)) b = test (pack S (mark P) (fun p => b p.val)) := by
  have hs : ∀ q ∈ S.image (fun p : Nat.Primes => p.val), unit12 q := by
    intro q hq
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hq
    exact unit_of_large p (good p hp)
  have hi : Set.InjOn (fun p : Nat.Primes => p.val) (↑S : Set Nat.Primes) :=
    fun _ _ _ _ h => Subtype.ext h
  have he := (recover (by left; rfl : unit12 1) _ hs b P).1
  simp only [quaternionTest]
  rw [packet_re,he,test,total,read,ClassReadout.mass,Finset.sum_image hi,Finset.sum_image hi]
  norm_num [label,LiuDifference.total]

def extend (a : Nat.Primes → ℝ) (p : ℕ) : ℝ :=
  if h : p.Prime then a ⟨p,h⟩ else 0

theorem quaternion_eq (P : PlaceChoices) (S : Finset Nat.Primes) (a : Nat.Primes → ℝ)
    (good : ∀ p ∈ S, 23 < p.val) :
    quaternionTest P (S.image (fun p : Nat.Primes => p.val)) (extend a) = LiuDifference.discrepancy Upper S a := by
  rw [quaternion_matrix P S _ good]
  have he : (fun p : Nat.Primes => extend a p.val) = a := by
    funext p
    rw [extend,dite_eq_left p.property]
    exact congrArg a (Subtype.ext rfl)
  rw [he,score_eq P S a good]

end FieldTarget.LiuMarks
#print axioms FieldTarget.LiuMarks.quaternion_eq
#print axioms FieldTarget.LiuMarks.score_eq
#print axioms FieldTarget.LiuMarks.turn_relation
