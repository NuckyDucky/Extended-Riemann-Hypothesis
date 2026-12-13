import OrbitGrid
import OrbitOptimal
import OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Scene
import OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Peel.Geometry
import OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Peel
import OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Transfer
import OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Seed.EndpointStable
import OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.JobSuccess
import OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Fan.Splitting
import OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Theorem
import OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Integer.Realization
import OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Peel.Job
import OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Tag.Job
import OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Fan.Tree
import OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Birth.Can
import Batteries.Tactic.OpenPrivate
import OrbitFits
import OrbitPads
import OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Finish
import OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Merge
import OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Birth.Ops
import OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Seed.Basic

/-!
# Digit circuits on a minimum clock grid

The pitch, clock job and batch assemblies adapt OpenAI math
Clock/Geometry/Theorem, Clock/JobTheorem and Clock/Upgrade/Finish,
revision 0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.
The new grid uses the exact number of subdivisions required on each span.
-/
namespace FieldTarget.OrbitJob
open OAI.NumberTheory.Transcendence.Tensor (Plane)
open Filter NumberField OAI.NumberTheory.ExtendedRiemannHypothesis
open Clock

section
open Fan (Bin)
open OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry

variable {p : Params}

private theorem or_tiny {D : ℝ} {U : Cell} {region : Plane → Prop} {P : Momentum}
    (wall : ∀ x, ¬ region x → D * ‖x‖ ≤ U.support x)
    (h : ∀ᶠ x in P.rigid, U.support x ≤ 3 / 4) :
    ∀ᶠ x in P.rigid, region x ∨ D * ‖x‖ ≤ 1 :=
  h.mono fun x hx ↦ or_iff_not_imp_left.mpr fun h' ↦
    (wall x h').trans (hx.trans (by norm_num))

/-- For each pitch there is a fan providing both Peel geometry and speed control. -/
theorem geometry (j : Pitch p) :
    ∃ (n : ℕ) (fan : Fan n) (time : Bin n → ℝ) (ends : Finset (Bin n)),
      16000*p.m*p.B ≤ n ∧ n ≤ 16000*p.m*p.B+2 ∧
      (Fintype.card (Bin n) : ℝ) ≤ Real.exp ((p.B : ℝ) ^ 4) ∧
      (∀ i j, time i - time j ≤ 4 / p.q) ∧
      (∃ h, PeelGeom p j.Ux.support fan.inside time ends h) ∧
      (∀ walls : Bin n → Cell,
        (∀ i P, P ∉ fan.inside i → p.Z * ‖P‖ ≤ (walls i).support P) →
          Nonempty (Tag.Speed p (j.scene fan time ends walls))) := by
  let c : Frame p := ⟨j.Ix, j.Iy, j.Iw, j.triple⟩
  obtain ⟨g, hg, _⟩ := OrbitGrid.optimal c
  have hb := OrbitGrid.bounds c
  rw [← hg] at hb
  refine ⟨g.n, g.fan, g.time, g.ends, hb.1, hb.2, g.card_le, g.span,
    ⟨_, g.peel j.Ux.support_nonneg_apply j.wx⟩, fun walls hw ↦ ?_⟩
  apply Grid.speed_scene (g := g)
  exact {
    time := rfl
    ends := rfl
    anchor := or_tiny j.wy
    letter := or_tiny j.wx
    cone := by
      intro i P h
      simp only [g.fan.mem_cover_iff]
      apply (eventually_all_finite (g.fan.sides i).finite_toSet).mpr
      intro v hv
      exact (P.eventually_inner_ge_iff v 0).mono fun _ h' ↦ h'.mpr (h v hv)
    safe := fun {i} ↦ or_tiny (region := (· ∈ g.fan.inside i)) (hw i)
    endpoint := fun h ↦
      (j.Iw.stable_endpoint.eventually h).mono fun _ hx ↦ ClockSector.endpoint_of.mp hx
    rest := fun h ↦
      ((Momentum.stable_clockHoriz.and j.Iw.stable_endpoint.not).eventually h).mono
        fun _ hx ↦
          let hs := Momentum.clockHoriz_of.mp hx.1
          ⟨hs, fun hw ↦ hx.2 (ClockSector.endpoint_of.mpr ⟨hs, hw⟩)⟩
  }

end

/-- The job theorem, assuming the fan split theorem. -/
theorem jobs (split : Fan.SplittingThm) : JobThm := by
  intro K _ _
  obtain ⟨b, h⟩ := realization split K
  refine ⟨b, ?_⟩
  intro p hb γ η pos le S j held small
  obtain ⟨n, fan, time, ends, _, _, card, span, ⟨_, peel⟩, speed⟩ := geometry j.toPitch
  obtain ⟨e, he⟩ := formulaThm p time card span
  obtain ⟨walls, hw, run⟩ := h p hb fan card he ends pos le S j.letter j.y small.2 small.1
  obtain ⟨speed⟩ := speed walls hw
  refine run.weaken fun T f r hr => ?_
  have held' := held.comap f f.map
  have tr := hr.2
  rw [← show (j.comap f).letter = (fun l => j.letter l ∘ f) from funext (j.comap_letter f)] at tr
  exact ⟨hr.1, (j.comap f).tag speed he held' tr,
    (j.comap f).peel (fun _ i _ h h' => fan.unique h (fan.inside_subset_cover i h'))
      peel hw he held' tr⟩

open Primes Clock.Upgrade
variable {K : Type} [Field K] [NumberField K]

open Birth Resonance
open private HasDigit HasDigit.mono walls Batch.finish from
  OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Finish

theorem digit [FiniteRead] (split : Fan.SplittingThm) (pulse : Resonance.PulseTheorem)
    (Q : DigitPrime K) (hq : 1000000 ≤ Q.q)
    (sa : ScaleParams) (H : ColdPrice K) (J : ColdPrice (ZMod Q.q)) :
    HasDigitCircuits Q sa H J := by
  obtain ⟨lo,seeds⟩ := pulse Q hq sa H J
  obtain ⟨B₁, bit⟩ := OrbitPads.bits K Q
  obtain ⟨B₂, job⟩ := jobs split K
  obtain ⟨L, hL⟩ := lo
  obtain ⟨C, hC⟩ := seeds
  refine ⟨max L (D C), ?_⟩
  filter_upwards [hL, hC, Scale.tendsto_b.eventually (OrbitOptimal.uniform Q hq C (max B₁ B₂) sa.c_pos)]
    with s lows highs sz0
  obtain ⟨sz, large, _, _⟩ := sz0 s le_rfl le_rfl
  obtain ⟨lb₁, lb₂⟩ := max_le_iff.mp large
  intro d F hF
  change ∀ᶠ n in Filter.atTop, HasDigit Q H J (max L (D C)) d F n
  by_cases hd : d.low
  · exact (lows d F hd hF).mono fun _ h => HasDigit.mono h (le_max_left _ _)
  refine (highs d hd F hF).mono fun n seed => HasDigit.mono ?_ (le_max_right _ _)
  obtain ⟨E, _, _, V, o, seed⟩ := seed
  obtain ⟨bank, valid⟩ := seed.bank
  -- Choose clock parameters, instantiate the bit theorem.
  let p := sz.params valid.M_lower valid.M_upper
  have small : p.B ^ 500 ≤ s.b := by
    rw [show p.B = sz.B from rfl]
    exact sz.B_small
  obtain ⟨bits⟩ := bit p lb₁ rfl C s.b small s.b_le_m valid.M_upper
    E V n bank.X valid.card_X bank.x bank.Ux
    (fun a j e => (valid.width_x a j e).mono sz.width_le)
    valid.holds_x (walls valid)
  let b : Batch Q s C n := ⟨sz, State.mk E V, bank, o, valid, bits⟩
  exact Batch.finish b (job p lb₂) d hd hF seed.height seed.birth seed.standalone

end FieldTarget.OrbitJob

#print axioms FieldTarget.OrbitJob.geometry
#print axioms FieldTarget.OrbitJob.jobs
#print axioms FieldTarget.OrbitJob.digit
