import PrimeOrbEnergy29
import Mathlib.Order.Filter.Finite

/-!
# A single cofinal family of failures

All constants precede the choice of width. The quotient may repeat and skip
values. Only unboundedness of the image on the chosen set matters.
The polygon, exact patch and schedule statements below are different inputs.
-/

noncomputable section
namespace PrimeOrb.Cofinal
open Filter FieldTarget FieldTarget.CylinderTest
open OAI.NumberTheory.Transcendence.Tensor.Diagonal
open Patch Descent

set_option linter.concreteInstances false
set_option maxHeartbeats 1600000
set_option maxRecDepth 6500
set_option exponentiation.threshold 6200

/-- Reindex only on the successful subsequence. -/
theorem quotient {P Q : ℕ → Prop} {J : ℕ} (hj : 0 < J)
    (h : ∃ᶠ w in atTop, P w) (step : ∀ᶠ w in atTop, P w → Q (w/J)) :
    ∃ᶠ n in atTop, Q n := by
  intro away
  obtain ⟨m,hm⟩ := eventually_atTop.mp away
  obtain ⟨w,hw,hit,late⟩ := (h.and_eventually (step.and (eventually_ge_atTop (m*J)))).exists
  exact hm (w/J) ((Nat.le_div_iff_mul_le hj).mpr late) (hit hw)

/-- No admissibility hypotheses on the three fixed parameters are used. -/
def Failure : Prop :=
  ∃ K L H : ℕ, ∃ᶠ w : ℕ in atTop, ¬ CanExpand K (12000*K+3) L H w

theorem separation (h : Failure) : Separation := by
  obtain ⟨K,L,H,bad⟩ := h
  obtain ⟨C,D,hD,step⟩ := failed_patch_by_energy K L H
  exact ⟨C,D,hD,quotient (J := divisor K) (Nat.succ_pos _) bad step⟩

/-- Even an adversarial choice among a finite menu gives the same input.
This does not assert monotonicity in the exponent windows. -/
theorem menu {ι : Type} [Finite ι] (K L H : ι → ℕ)
    (h : ∃ᶠ w : ℕ in atTop, ∃ i, ¬ CanExpand (K i) (12000*K i+3) (L i) (H i) w) :
    Failure := by
  obtain ⟨i,hi⟩ := frequently_exists.mp h
  exact ⟨K i,L i,H i,hi⟩

theorem iff_not_eventual : Failure ↔
    ¬ (∀ K L H : ℕ, ∀ᶠ w in atTop, CanExpand K (12000*K+3) L H w) := by
  simp only [Failure, not_eventually, not_forall]

/-- This input is already available from the older two-run construction.
The implication itself refers to no proof of that input. -/
theorem of_not_rule (h : ¬ PatchRule) : Failure := by
  apply iff_not_eventual.mpr
  intro all
  exact h (fun K => ⟨12000*K+3, by omega, fun L H _ _ => all K L H⟩)

/-- Before the exact decoder, even a failed approximation with any fixed
positive count divisor suffices. There is no hypothesis on other polygons. -/
def HardPolygon : Prop :=
  ∃ N C A D : ℕ, 0 < D ∧ ∃ᶠ w : ℕ in atTop,
    ∃ s : ℕ, 0 < s ∧ s ≤ N ∧ ∃ P : Polygon N w s,
      P.Small C ∧ ¬ P.Approx (A*w) (w/D)

theorem of_polygon (h : HardPolygon) : Separation := by
  obtain ⟨N,C,A,D,hD,bad⟩ := h
  let J := N*N+1
  have hJ : 0 < J := Nat.succ_pos _
  let M := Energy.cap N
  let k := Energy.steps M J
  have pays : ∀ᶠ w : ℕ in atTop, M*w < k*(2*(w/J)) :=
    (Energy.least M J k hJ).mpr le_rfl
  obtain ⟨c,d,hd,ih⟩ := descend_by_energy N J hJ (Nat.le_succ _) k C A D hD
  refine ⟨c,d,hd,quotient hJ bad ?_⟩
  filter_upwards [pays, ih] with w bound run hard
  obtain ⟨s,hs,hN,P,hP,hno⟩ := hard
  by_contra noTest
  exact hno (run noTest s hs hN P hP ((Energy.bound P.web hP.load).trans_lt bound))

theorem order (h : Separation) : Four.Failure :=
  fun buy => Direct.cannot_buy h (buy.buy rfl)

theorem from_tests (h : Separation) : type_of% (@OrbArithmetic.price_pair) :=
  Four.pair (Four.of_failure (order h))

theorem pair (h : Failure) : type_of% (@OrbArithmetic.price_pair) :=
  from_tests (separation h)

theorem polygon_pair (h : HardPolygon) : type_of% (@OrbArithmetic.price_pair) :=
  from_tests (of_polygon h)

/-- A control that uses a historical schedule, with no missing interval. -/
theorem from_schedule : Failure := of_not_rule Schedule.not_patch

theorem control : type_of% (@OrbArithmetic.price_pair) := pair from_schedule

end PrimeOrb.Cofinal
end

#print axioms PrimeOrb.Cofinal.quotient
#print axioms PrimeOrb.Cofinal.separation
#print axioms PrimeOrb.Cofinal.menu
#print axioms PrimeOrb.Cofinal.iff_not_eventual
#print axioms PrimeOrb.Cofinal.of_not_rule
#print axioms PrimeOrb.Cofinal.of_polygon
#print axioms PrimeOrb.Cofinal.from_tests
#print axioms PrimeOrb.Cofinal.pair
#print axioms PrimeOrb.Cofinal.polygon_pair
#print axioms PrimeOrb.Cofinal.control
example : type_of% (@OrbArithmetic.price_pair) := @PrimeOrb.Cofinal.control
