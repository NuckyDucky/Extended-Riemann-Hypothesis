import BitStop
import OAI.NumberTheory.ExtendedRiemannHypothesis.Label.Reveal
import OAI.NumberTheory.ExtendedRiemannHypothesis.Comparison.Charge
/- Combine low_cost with OpenAI math Label/Reveal.center_reveal_many
and Comparison/Charge.charge_eq (Apache-2.0). -/
noncomputable section
namespace Orbit23
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.ExtendedRiemannHypothesis.Activation
open OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.High
open NumberField Primes OAI.NumberTheory.Transcendence.Tensor
open scoped Classical

open Filter Real FieldTarget AggregateReceiver SuperZetaResearch.Discriminant23SplitMass
local notation "K" => Discriminant23GaloisField
variable {Q : DigitPrime K} {P : ScaleParams} {s : Scale Q.q P} {C : ℕ}
    {L ι : Type} [Finite L] [Nonempty L] [Fintype ι] {n : ℕ} [NeZero n]
    {V : View Plane L} {lows : ι → Low Q L} {y : Fin n → L → 𝓞 K}
    {A : Type} [Field A] [IsAlgClosed A] (H : ColdPrice A) (i : K →+* A)
    (pf : H.ProductFormulaAt i) (J : ColdPrice (ZMod Q.q))
    (red : Extraction.IsReduction (H.global i) Q.res J)

def gapWidth (a : Low Q L) := (a.cell ⊔ Cell.seg a.dest).width - a.cell.width

include pf red

/-- The code need only complete the information already at the destination. -/
theorem code_bound (adm : Admissible Q s C V lows y)
    {X : ι → Type} [∀ j, Finite (X j)] (code : ∀ j, L → X j)
    (held : ∀ j, V.center.HoldsOn (lows j).cell (code j))
    (readout : ∀ j, (V ⊔ View.copy (lows j).dest (code j)).center.Holds
      (lows j).dest (lows j).x) :
    n * gain (H.restrict i) J V lows y ≤
      ∑ j, gapWidth (lows j) * (log (Nat.card (X j)) - log Q.q) := by
  let W := V ⊔ View.join fun j => View.copy (lows j).dest (code j)
  have c := (H.restrict i).center_reveal_many V code (fun j => (lows j).cell)
    (fun j => {(lows j).dest}) held
  simp only [View.copies_singleton,Cell.hull_singleton] at c
  have b := low_cost H i pf J red adm (show V ≤ W from le_sup_left) (by
    intro j
    apply (readout j).mono
    apply View.center_mono
    apply sup_le_sup le_rfl
    exact View.le_join _ j)
  simp only [mul_sub,Finset.sum_sub_distrib,gapWidth]
  have cost : charge lows = ∑ j, gapWidth (lows j) * log Q.q := by
    unfold charge
    apply Finset.sum_congr rfl
    intro j _
    rw [Low.charge_eq,mul_comm]; rfl
  rw [cost] at b
  unfold gapWidth W at b
  linarith only [b,c]

theorem alphabet_bound (adm : Admissible Q s C V lows y) :
    n * gain (H.restrict i) J V lows y ≤
      ∑ j, gapWidth (lows j) * (log (Nat.card (Set.range (lows j).x)) - log Q.q) := by
  apply code_bound H i pf J red adm (fun j => Set.rangeFactorization (lows j).x)
  · intro j
    exact (adm.low.holds j).of_fiber (fun _ _ h => Subtype.ext h)
  intro j
  apply View.Holds.actual
  intro a b h
  exact congrArg Subtype.val (h.1.2 rfl)

theorem large_signal (adm : Admissible Q s C V lows y)
    (profit : 0 < gain (H.restrict i) J V lows y) :
    ∃ j, 0 < gapWidth (lows j) ∧ Q.q < Nat.card (Set.range (lows j).x) := by
  have pos : 0 < (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have hit := (mul_pos pos profit).trans_le (alphabet_bound H i pf J red adm)
  have existsj : ∃ j, 0 < gapWidth (lows j) *
      (log (Nat.card (Set.range (lows j).x)) - log Q.q) := by
    by_contra! h
    exact hit.not_ge (Finset.sum_nonpos fun j _ => h j)
  obtain ⟨j,hj⟩ := existsj
  have g : 0 ≤ gapWidth (lows j) := sub_nonneg.mpr (Cell.width_mono le_sup_left)
  have up := pos_of_mul_pos_right hj g
  refine ⟨j,pos_of_mul_pos_left hj up.le,?_⟩
  by_contra! small
  have a : 0 < (Nat.card (Set.range (lows j).x):ℝ) := by
    exact_mod_cast Nat.card_pos
  exact (sub_pos.mp up).not_ge (log_le_log a (by exact_mod_cast small))

#print axioms code_bound
#print axioms alphabet_bound
#print axioms large_signal
end Orbit23
