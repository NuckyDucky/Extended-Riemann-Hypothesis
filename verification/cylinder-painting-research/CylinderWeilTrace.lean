import CylinderCornerInteraction
import S3PrimePowerHarvest
import CylinderWheelCountArea
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

namespace CylinderWeilTrace
open FieldTarget PrimeHorn
open Finset (univ)

abbrev RootPerm := Equiv.Perm (Fin 3)

/-- Unramified trace in the cylinder sign convention, with cyclotomic
residue r and Frobenius power k. The Euler derivative multiplies by log p. -/
def powerMark (g : RootPerm) (r : ZMod 12) (k : ℕ) : ℤ :=
  if r^k = 1 then -8*s3StandardTrace (g^k) else 0

/-- The regular traces of the degree-eight base and degree-twenty-four upper
quotients evaluated on the same Frobenius power. -/
theorem relative_trace (g : RootPerm) (r : ZMod 12) (k : ℕ) :
    powerMark g r k = (if r^k=1 ∧ Equiv.Perm.sign (g^k)=1 then 8 else 0) -
      (if r^k=1 ∧ g^k=1 then 24 else 0) := by
  have ht : ∀ q : RootPerm, -8*s3StandardTrace q =
       (if Equiv.Perm.sign q=1 then 8 else 0) - (if q=1 then 24 else 0) := by decide +kernel
  by_cases hr : r^k=1 <;> simp [powerMark,hr,ht]

theorem first_paint (g : RootPerm) (m : Move) (r : ZMod 12)
    (hu : m ≠ .ramified) (h : ∀ i, g i = m.mapSlot i) :
    3*powerMark g r 1 = if r=1 then 8*(InnerPaint.interaction m).re else 0 := by
  have htab : ∀ a : Move, a ≠ .ramified →
      a.coefficient = 1 - ((univ.filter (fun i : Fin 3 => a.mapSlot i = i)).card : ℤ) := by
    intro a ha
    cases a <;> first | decide +kernel | exact (ha rfl).elim
  by_cases hr : r=1 <;> simp [powerMark,hr,InnerPaint.interaction_scalar,
    s3StandardTrace,h,htab m hu]
  ring

/-- Dividing the integral paint by -6 sends the fixed mark to 1 and
the two turns to mutually inverse cube roots of unity in the same plane.
Clearing denominators keeps these identities in Hamilton's integral algebra. -/
theorem paint_cubic_orbit :
    InnerPaint.interaction .fixed = (-6 : Quaternion ℤ) ∧
    (InnerPaint.interaction .turn)^2 = -6 * InnerPaint.interaction .reverseTurn ∧
    (InnerPaint.interaction .reverseTurn)^2 = -6 * InnerPaint.interaction .turn ∧
    InnerPaint.interaction .turn * InnerPaint.interaction .reverseTurn = 36 := by
  rw [InnerPaint.interaction_table.1, InnerPaint.interaction_table.2.1,
    InnerPaint.interaction_table.2.2.1]
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem square_loses_residue_filter (g : RootPerm) (r : ZMod 12)
    (hr : r=1 ∨ r=5 ∨ r=7 ∨ r=11) :
    powerMark g r 2 = -8*s3StandardTrace (g^2) := by
  have h : r^2=1 := by rcases hr with h|h|h|h <;> rw [h] <;> decide
  simp [powerMark,h]

/-- Unweighted class sums on the six actual permutations. At a fixed unit
residue the square has mean -8, while the filtered first power has mean zero. -/
theorem trace_sums :
    (∑ g : RootPerm, powerMark g 1 1) = 0 ∧
    (∑ g : RootPerm, powerMark g 1 2) = -48 := by decide +kernel

/-- Center the square mark. The two three-cycles contribute +16 centered,
whereas the four remaining elements contribute -8 centered. -/
theorem centered_square (g : RootPerm) :
    powerMark g 1 2 + 8 = if s3StandardTrace g = -1 then 16 else -8 := by
  have h : ∀ a : RootPerm, powerMark a 1 2 + 8 =
      if s3StandardTrace a = -1 then 16 else -8 := by decide +kernel
  exact h g

/-- Integrating two lower bounds on the same staircase refines its global
floor. Levels on the second panel retain their original vertical origin. -/
theorem two_panel_lower (a b d f f₁ f₂ s₁ s₂ : ℝ) (hab : a ≤ b) (hbd : b ≤ d)
    (h₁ : f ≤ f₁) (h₂ : f ≤ f₂) (hs₁ : f₁*(b-a) ≤ s₁) (hs₂ : f₂*(d-b) ≤ s₂) :
    f*(d-a) ≤ f₁*(b-a)+f₂*(d-b) ∧ f₁*(b-a)+f₂*(d-b) ≤ s₁+s₂ := by
  constructor
  · nlinarith only [mul_nonneg (sub_nonneg.mpr h₁) (sub_nonneg.mpr hab),
                    mul_nonneg (sub_nonneg.mpr h₂) (sub_nonneg.mpr hbd)]
  · exact add_le_add hs₁ hs₂

open CylinderWheelCountArea

theorem shadow_split (first second : Events) (a b d level : ℝ) :
    shadow a level d (first++second) =
      shadow a level b first + shadow b (level+(first.map Prod.snd).sum) d second := by
  induction first generalizing a level with
  | nil =>
    cases second with
    | nil => simp [shadow]; ring
    | cons head tail =>
      rcases head with ⟨p,c⟩
      simp [shadow]; ring
  | cons head rest ih =>
    rcases head with ⟨p,c⟩
    simp only [List.cons_append, shadow, List.map_cons, List.sum_cons]
    rw [ih]
    simp only [add_assoc]

theorem two_panel_score (first second : Events) (a b d f₁ f₂ : ℝ)
    (h₁ : aboveFloor f₁ a 0 b first)
    (h₂ : aboveFloor f₂ b (first.map Prod.snd).sum d second) :
    ((first++second).map (fun e => e.1*e.2)).sum ≤
      ((first++second).map Prod.snd).sum*d - f₁*(b-a) - f₂*(d-b) := by
  rw [weighted_sum_eq_rectangle_sub_shadow (first++second) a 0 d, shadow_split]
  simp only [zero_add, zero_mul, sub_zero]
  linarith [shadow_lower first f₁ a 0 b h₁,
    shadow_lower second f₂ b (first.map Prod.snd).sum d h₂]

/-- Weak derivative of a finite family of raw window pulses. An event of
mass w at t enters with +w and leaves with -w one window width later. -/
theorem pulse_boundary {ι : Type*} (events : Finset ι) (time mass : ι → ℝ)
    (width : ℝ) (f df : ℝ → ℝ) (hf : ∀ x, HasDerivAt f (df x) x)
    (hc : Continuous df) :
    (∑ e ∈ events, -(mass e) * ∫ u in time e..time e + width, df u) =
      ∑ e ∈ events, mass e * (f (time e) - f (time e + width)) := by
  apply Finset.sum_congr rfl
  intro e _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hf u)
    (hc.intervalIntegrable _ _)]
  ring

/-- Half the positive area accumulated between consecutive jumps, where a
normalized score decays by the factor exp(-Δu/2). Each pair stores the
one-sided normalized scores before and after a jump. -/
def positiveDecay (start finish : ℝ) : List (ℝ × ℝ) → ℝ
  | [] => max start 0 - max finish 0
  | (before, after) :: rest =>
      max start 0 - max before 0 + positiveDecay after finish rest

theorem positive_decay_from_jumps (events : List (ℝ × ℝ)) (start finish : ℝ) :
    positiveDecay start finish events = max start 0 - max finish 0 +
      (events.map (fun e => max e.2 0 - max e.1 0)).sum := by
  induction events generalizing start with
  | nil => simp [positiveDecay]
  | cons e rest ih =>
    rcases e with ⟨before, after⟩
    simp only [positiveDecay, List.map_cons, List.sum_cons, ih]
    ring

/-- Replacing the cubic-turn Euler factor by the fixed one in the
degree-24 field multiplies the relative product by this nonzero factor. -/
theorem fixed_turn_ratio_ne_zero (z : ℂ) (hz : ‖z‖ < 1) :
    (1-z^3)^8 / (1-z)^24 ≠ 0 := by
  have h₁ : z ≠ 1 := by
    rintro rfl
    simp at hz
  have h₃ : z^3 ≠ 1 := by
    intro h
    have hn : ‖z^3‖ < 1 := by
      rw [norm_pow]
      exact pow_lt_one₀ (norm_nonneg _) hz (by decide)
    simp [h] at hn
  exact div_ne_zero (pow_ne_zero _ (sub_ne_zero.mpr (Ne.symm h₃)))
    (pow_ne_zero _ (sub_ne_zero.mpr (Ne.symm h₁)))

/-- Active restricted primes, using the right-continuous cutoff convention. -/
def primesWithRootCount (cutoff roots : ℕ) : List ℕ :=
  ((primesBelow (cutoff+1)).filter fun p => cutoff < 2*p && p%12 == 1).filter
    fun p => cubicRootCount p == roots

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem examples_829_853 :
    primesWithRootCount 829 0 = [541, 577, 601, 673] ∧
    primesWithRootCount 829 3 = [829] ∧
    primesWithRootCount 853 0 = [541, 577, 601, 673] ∧
    primesWithRootCount 853 3 = [829, 853] := by
  -- Filter by interval and residue before asking Lean to check primality.
  have sieve (n : ℕ) :
      (primesBelow (n+1)).filter (fun p => n < 2*p && p%12 == 1) =
        ((List.range (n+1)).filter fun p => n < 2*p && p%12 == 1).filter
          (fun p => decide p.Prime) := by
    simp only [primesBelow, List.filter_filter, Bool.and_comm]
  unfold primesWithRootCount
  simp only [sieve]
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- In the weighted paint total, correct labels cancel in the difference.
The two directions of error contribute opposite signs and retain log p.
The unweighted mismatch-count identity is the specialization weight = 1. -/
theorem signed_label_error {ι : Type*} (primes : Finset ι) (actualFixed predictedFixed : ι → Bool)
    (weight : ι → ℝ) :
    (∑ p ∈ primes, (if actualFixed p then -2 else 1) * weight p) -
      (∑ p ∈ primes, (if predictedFixed p then -2 else 1) * weight p) =
      3 * ((∑ p ∈ primes, if predictedFixed p && !actualFixed p then weight p else 0) -
           (∑ p ∈ primes, if actualFixed p && !predictedFixed p then weight p else 0)) := by
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p _
  cases actualFixed p <;> cases predictedFixed p <;> simp <;> ring

end CylinderWeilTrace

#print axioms CylinderWeilTrace.first_paint
#print axioms CylinderWeilTrace.paint_cubic_orbit
#print axioms CylinderWeilTrace.relative_trace
#print axioms CylinderWeilTrace.square_loses_residue_filter
#print axioms CylinderWeilTrace.trace_sums
#print axioms CylinderWeilTrace.centered_square
#print axioms CylinderWeilTrace.two_panel_lower
#print axioms CylinderWeilTrace.shadow_split
#print axioms CylinderWeilTrace.two_panel_score
#print axioms CylinderWeilTrace.pulse_boundary
#print axioms CylinderWeilTrace.positive_decay_from_jumps
#print axioms CylinderWeilTrace.fixed_turn_ratio_ne_zero
#print axioms CylinderWeilTrace.examples_829_853
#print axioms CylinderWeilTrace.signed_label_error
