import AxisSparse
import AxisCofinal
import AxisBudget

/-!
# The sparse price criterion and its exact obstruction

There are three independent choices. A label determines an exponent,
an arbitrarily small reciprocal fixes a band parameter, and a cofinal
family of powers supplies the common bases. Every scale may use its own
compatible prices. The existing construction discharges this criterion.
-/
namespace FieldTarget.AxisSigned
open Filter NumberField
open OAI.NumberTheory.ExtendedRiemannHypothesis
open Primes AxisBudget AxisCollision PrimePairs

/-- A field needs one digit prime and sparse tests. -/
def Criterion : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [IsGalois ℚ K],
    ∃ Q : DigitPrime K, Tests Q

theorem sufficient (works : Criterion) : _root_.ExtendedRiemannHypothesis.Statement := by
  apply AxisSparse.conclusion AxisSparse.signal
  intro K _ _ _
  obtain ⟨Q,h⟩ := works K
  exact ⟨Q.q,Q.prime_q,AxisCofinal.control Q (promote Q h)⟩

variable {K : Type} [Field K] [NumberField K]

/-- One exponent defeats all sufficiently large denominators. For every
budget and every sufficiently late power, there is a realizable core such
that every covering scale fails for every allowed smaller budget. -/
def Losing (Q : DigitPrime K) : Prop :=
  ∃ (J : ℕ) (hj : 100000 ≤ J), ∀ᶠ d : ℕ in atTop, ∀ C : ℕ,
    ∀ᶠ k : ℕ in atTop, ∃ t : Scale Q.q (AxisBudget.sample J hj d),
      t.b = Q.q ^ k ∧ ∀ s : Scale Q.q (AxisBudget.sample J hj d),
        s.b = Q.q ^ k → t.core.carrier ⊆ s.core.carrier →
        ∀ D : ℕ, D ≤ C → ¬ Hit Q D s

theorem losing_iff (Q : DigitPrime K) : Losing Q ↔ ¬ Tests Q := by
  constructor
  · rintro ⟨J,hj,allD⟩ h
    obtain ⟨d,⟨C,works⟩,fail⟩ := ((h J hj).and_eventually allD).exists
    obtain ⟨k,good,t,ht,none⟩ := (works.and_eventually (fail C)).exists
    obtain ⟨s,hs,sub,D,hD,hit⟩ := good t.core.carrier ⟨t,ht,rfl⟩
    exact none s hs sub D hD hit
  · intro h
    obtain ⟨J,h⟩ := not_forall.mp h
    obtain ⟨hj,h⟩ := not_forall.mp h
    rw [not_frequently] at h
    refine ⟨J,hj,h.mono ?_⟩
    intro d hd C
    have late := not_exists.mp hd C
    rw [not_frequently] at late
    filter_upwards [late] with k hk
    obtain ⟨U,fail⟩ := not_forall.mp hk
    obtain ⟨⟨t,ht,he⟩,none⟩ := not_imp.mp fail
    subst U
    exact ⟨t,ht,fun s hs sub D hD hit => none ⟨s,hs,sub,D,hD,hit⟩⟩

theorem field_of_failure (bad : ¬ _root_.ExtendedRiemannHypothesis.Statement) :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K) (_ : IsGalois ℚ K),
      ∀ Q : DigitPrime K, Losing Q := by
  by_contra h
  apply bad
  apply sufficient
  intro L _ _ _
  by_contra miss
  exact h ⟨L,inferInstance,inferInstance,inferInstance,fun Q =>
    (losing_iff Q).mpr (not_exists.mp miss Q)⟩

theorem provided : Criterion := by
  intro L _ _ _
  obtain ⟨Q,h⟩ := AxisCollision.wins L
  exact ⟨Q,of_full Q h⟩

/-- Evaluate both inequalities on the same field, prime, reciprocal,
power, core, width and successful witness. -/
theorem supplied_erh : _root_.ExtendedRiemannHypothesis.Statement := by
  by_contra h
  obtain ⟨L,_,_,_,fail⟩ := field_of_failure h
  obtain ⟨Q,w⟩ := provided L
  exact (losing_iff Q).mp (fail Q) w

end FieldTarget.AxisSigned

#print axioms FieldTarget.AxisSigned.sufficient
#print axioms FieldTarget.AxisSigned.losing_iff
#print axioms FieldTarget.AxisSigned.field_of_failure
#print axioms FieldTarget.AxisSigned.provided
#print axioms FieldTarget.AxisSigned.supplied_erh
