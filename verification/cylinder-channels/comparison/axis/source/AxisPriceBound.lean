/-
The conversion from a defect to a transaction uses grid_finance
and the coupon construction of OpenAI math (Apache-2.0),
revision 0a7d702ba75db81ba09de7600adeefcd637588c1,
Schanuel/TensorHeight/{Amplification,Boundary}.lean.
-/
import Batteries.Tactic.OpenPrivate
import AxisPricePair
import OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.Amplification
import OAI.NumberTheory.Transcendence.Schanuel.Cube.Plane

/-!
# A finite price inequality on an integral tensor

The hypothesis on devices concerns just two tagged tests on the same
layout. Scaling the sites removes the fixed fee in the comparison.
-/
namespace FieldTarget.AxisPrice

open OAI.NumberTheory.Transcendence Tensor Schanuel.TensorPrice Schanuel.TensorHeight
open Schanuel.Cube
open private grid_finance from OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.Amplification
open scoped Classical

noncomputable section

variable {K S X : Type} [Field K] {H : Price K Plane}

/-- Only integral targets and two tests at a time. -/
def Pairs (H : Price K Plane) : Prop :=
  ∀ {S X : Type} [Finite S] [Nonempty S] [Fintype X] (s : S → Plane)
    (L : Layout S X) (v z : X → K), v ≠ 0 → IntegralEntries v →
    ∃ w : Outline H, ∀ t : ℕ, ∃ d : Device K S w.B, t ≤ d.N ∧
      Good w s (Raw.of L v).obj {tag (Raw.of L v).obj, tag (Raw.of L z).obj} d

theorem pairs_of_square (square : Square H) : Pairs H := by
  intro S X _ _ _ s L v z _ _
  exact square s _ _

private theorem insert_zero {s : S → Plane} {x : Obj K S} {U : Finset (Obj K S)}
    {w : Outline H} {d : Device K S w.B} (g : Good w s x U d) :
    Good w s x (insert 0 U) d where
  sparse := g.sparse
  lower := g.lower
  rough := g.rough
  upper := by
    intro B _ f q hq
    obtain ⟨p, e, cost, err, pos, sum, test⟩ := g.upper f q hq
    refine ⟨p, e, cost, err, pos, sum, fun i y hy => ?_⟩
    rcases Finset.mem_insert.mp hy with rfl | hy
    · simpa using pos i
    exact test i y hy

variable [Laws] [NumberField K]

private theorem deny (metric : H.d = dist) (s : S → Plane)
    (sale : PriceDefect (H.pull s))
    (supply : ∃ w : Outline H, ∀ t : ℕ, ∃ d : Device K S w.B, t ≤ d.N ∧
      Good w s sale.tile sale.tests d) : False := by
  obtain ⟨w, devices⟩ := supply
  obtain ⟨a, b, unit⟩ := w.unit
  have one : (H.pull w.b).d a b = 1 := by rw [H.d_pull, metric, unit]
  obtain ⟨D, C, Y, gap, off⟩ := coupons _ one w.nhds
    (add_nonneg w.nonneg ((H.pull s).nonneg sale.tile)) w.C
  apply gap.not_ge
  apply Price.pay_tx
  apply Finance.tx
  intro T _ _ f
  exact grid_finance sale devices off f

variable [Finite S] [Nonempty S] [Fintype X] {L : Layout S X} {v z : X → K}
  {M B : ℕ}

/-- A single pair already obeys a strict inequality before scaling. -/
theorem strict_pair (metric : H.d = dist) (pairs : Pairs H) (s : S → Plane)
    (hv : v ≠ 0) (hi : IntegralEntries v) (hm : 0 < M)
    (he : ∀ σ : K →+* ℂ, LocalBound (some σ) (v-z) (-2 * (M:ℝ) - 4))
    (hb : ∀ σ : K →+* ℂ, LocalBound (some σ) z ((B:ℝ) - M - 4)) :
    (M:ℝ) * (H.pull s (Raw.of L v).obj - H.pull s (Raw.of L z).obj) <
      ((M:ℝ) + B) * (20 + 2 * (H.pull s).width id) := by
  let p := H.pull s
  let r := (20 + 2 * p.width id) / (M : ℝ)
  have m : (0:ℝ) < M := by exact_mod_cast hm
  have hr : 0 ≤ r := by
    have := p.width_nonneg id
    unfold r
    positivity
  have hmr : r * M = 20 + 2 * p.width id := div_mul_cancel₀ _ m.ne'
  by_contra! bad
  have cheap : AtMost p (Raw.of L z).obj
      (p (Raw.of L v).obj - 20 - 2 * p.width id - r * B) := by
    intro _
    apply le_of_mul_le_mul_left _ m
    change ((M:ℝ) + B) * (20 + 2 * p.width id) ≤
      (M:ℝ) * (p (Raw.of L v).obj - p (Raw.of L z).obj) at bad
    linarith only [bad, congrArg (fun t : ℝ => t * B) hmr]
  obtain ⟨sale, tile, tests⟩ := pair_defect p (L := L) (Raw.obj_ne.mpr hv) hi hr hmr.ge he hb cheap
  refine deny metric s sale ?_
  rw [tile, tests]
  obtain ⟨w, supply⟩ := pairs s L v z hv hi
  refine ⟨w, fun t => ?_⟩
  obtain ⟨d, big, g⟩ := supply t
  exact ⟨d, big, insert_zero g⟩

/-- One-shot bound in bits. There is no mixed-place height assumption
and no quantifier over powers of the given tensor. -/
theorem finite_pair (metric : H.d = dist) (hom : Homog H) (pairs : Pairs H)
    (s : S → Plane) (hv : v ≠ 0) (hi : IntegralEntries v) (hm : 0 < M)
    (he : ∀ σ : K →+* ℂ, LocalBound (some σ) (v-z) (-2 * (M:ℝ) - 4))
    (hb : ∀ σ : K →+* ℂ, LocalBound (some σ) z ((B:ℝ) - M - 4)) :
    (M:ℝ) * (H.pull s (Raw.of L v).obj - H.pull s (Raw.of L z).obj) ≤
      2 * ((M:ℝ) + B) * (H.pull s).width id := by
  let gap := (M:ℝ) * (H.pull s (Raw.of L v).obj - H.pull s (Raw.of L z).obj) -
    2 * ((M:ℝ) + B) * (H.pull s).width id
  by_contra! h
  have hp : 0 < gap := sub_pos.mpr h
  let a := 20 * ((M:ℝ) + B) / gap
  have ha : 0 < a := by unfold a; positivity
  have eq : a * gap = 20 * ((M:ℝ) + B) := div_mul_cancel₀ _ hp.ne'
  have g := strict_pair (L := L) metric pairs (fun i => a • s i) hv hi hm he hb
  unfold gap at eq
  unfold Price.width at g eq
  rw [hom.place ha.le, hom.place ha.le, hom.place ha.le] at g
  linarith only [g, eq]

end
end FieldTarget.AxisPrice

#print axioms FieldTarget.AxisPrice.Pairs
#print axioms FieldTarget.AxisPrice.pairs_of_square
#print axioms FieldTarget.AxisPrice.strict_pair
#print axioms FieldTarget.AxisPrice.finite_pair
