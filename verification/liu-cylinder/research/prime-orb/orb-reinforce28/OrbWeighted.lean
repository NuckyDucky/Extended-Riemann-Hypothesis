import OrbNormal
import OrbAggregate
import OrbGrand

/-! Apply simultaneous control to every embedded field.
The proof of 'quiet' uses only the pointwise hypothesis. The supported
instance discharges that hypothesis through the volume theorem. -/
noncomputable section
namespace PrimeOrb.Embedded
open Filter FieldTarget NumberField OrbArithmetic.Common
open OAI.NumberTheory.ExtendedRiemannHypothesis Primes
open scoped Classical
set_option linter.concreteInstances false
set_option maxHeartbeats 1600000
set_option maxRecDepth 6400

section
variable {k K : Type} [Field k] [NumberField k] [Field K] [NumberField K]
    [IsGalois ℚ K] [Fintype Gal(K/ℚ)] (i : k →+* K) {t : ℝ} {q : ℕ}

theorem quiet (ht : 0 ≤ t) (hu : t < 1) (hq : 1 < q)
    (h : ∀ P : ScaleParams, ∀ᶠ s in Scale.large q P, Dip K s s.b) :
    Single.Quiet (Module.finrank ℚ K) (weight i t) := by
  refine ⟨q,hq,fun P => ?_⟩
  filter_upwards [h P] with s dip
  obtain ⟨u,mem,small⟩ := dip.mix
  have low := small Gal(K/ℚ) id (coefficient i t)
    (fun g => (coefficient_pos i ht hu g).le) (mass_one i ht hu)
  exact fun ex => low.not_ge (ex u mem)

theorem served (ht : 0 ≤ t) (hu : t < 1) :
    Single.Quiet (Module.finrank ℚ K) (weight i t) := by
  obtain ⟨Q,hq⟩ := hasDigitPrimes K 1000000
  exact quiet i ht hu Q.prime_q.one_lt (at_base Q hq.le)

include i in
theorem every_subfield : ArtinPrimitiveRootsConjecture.DedekindZetaRH k :=
  one i (served i LiuOneWeight.range.1.le (LiuOneWeight.range.2.trans_lt (by norm_num)))
end

theorem paid (k : Type) [Field k] [NumberField k] {t : ℝ} (ht : 0 ≤ t) (hu : t < 1) :
    canonical k t := by
  let K := RationalNormalClosure k
  let : Fintype Gal(K/ℚ) := Fintype.ofFinite _
  exact served (algebraMap k K) ht hu

theorem rational_pair (k : Type) [Field k] [NumberField k] :
    ArtinPrimitiveRootsConjecture.DedekindZetaRH k :=
  pair_field k (paid k (by norm_num) (by norm_num)) (paid k (by norm_num) (by norm_num))

theorem statement : _root_.ExtendedRiemannHypothesis.Statement :=
  conclusion fun k _ _ => paid k LiuOneWeight.range.1.le (LiuOneWeight.range.2.trans_lt (by norm_num))

theorem grand : GrandRH.DedekindRH.{0} := PrimeOrb.Grand.of_statement statement

#print axioms quiet
#print axioms served
#print axioms every_subfield
#print axioms paid
#print axioms rational_pair
#print axioms statement
#print axioms grand
end PrimeOrb.Embedded
