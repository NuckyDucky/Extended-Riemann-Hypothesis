import OrientationCost
import Oriented23
import OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Digit.Residue
/- Nick's ordered sign in the second position of the OpenAI math
Resonance/Integration/Foundation input. The experiment below does
not assume a tag test or a field price. -/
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


open Plane23.Signed

def pack (Q : DigitPrime K) (d : 𝓞 K) (e : ZMod Q.q × Bool) :=
  Q.repOne e.1 + Q.α * (d * sign9 (𝓞 K) e.2)

theorem residue (d : 𝓞 K) (e : ZMod Q.q × Bool) :
    Q.res (pack Q d e) = e.1 := by simp [pack]

theorem packed {d : 𝓞 K} (hd : d ≠ 0) : Function.Injective (pack Q d) := by
  rintro ⟨a,b⟩ ⟨u,v⟩ h
  have e := congrArg Q.res h
  simp only [residue] at e
  change a = u at e
  subst u
  simp only [pack] at h
  have k := mul_left_cancel₀ hd (mul_left_cancel₀ Q.α_ne_zero (add_left_cancel h))
  exact Prod.ext rfl (sign_injective (by norm_num : (18 : 𝓞 K) ≠ 0) k)

theorem packed_card {d : 𝓞 K} (hd : d ≠ 0) :
    Nat.card (Set.range (pack Q d)) = Q.q * 2 := by
  rw [← Nat.card_congr (Equiv.ofInjective _ (packed hd))]
  simp [Nat.card_eq_fintype_card,ZMod.card]

/-- Computation and convexity cannot move a distinction away
from the origin if that is its only source. -/
theorem localized {E X : Type} {W : View Plane E} {a b : E}
    (rel : ∀ u, u ≠ 0 → W.rel u a b)
    {u : Plane} {x : E → X} (h : W.Holds u x) : u ≠ 0 → x a = x b := by
  induction h with
  | actual z => exact fun nz => z (rel _ nz)
  | combine _ _ f ih ik => exact fun nz => f _ _ (ih nz) (ik nz)
  | @segment s t _ _ _ _ _ _ _ _ _ ih ik =>
    intro ne
    by_cases hs : s = 0
    · exact ik (fun ht => ne (by simp [hs,ht]))
    exact ih hs

theorem fresh_pack {d : 𝓞 K} (hd : d ≠ 0) (u : Plane) (hu : u ≠ 0) :
    ¬ (View.copy u (fun e => Q.res (pack Q d e))).center.Holds u (pack Q d) := by
  intro h
  let a : ZMod Q.q × Bool := (0,false)
  let b : ZMod Q.q × Bool := (0,true)
  have ne : a ≠ b := by simp [a,b]
  apply ne
  apply packed hd
  refine localized ?_ h hu
  intro t nz
  exact ⟨fun _ => by simp [residue,a,b],fun e => (nz e).elim⟩

include pf red in
/-- A profitable admissible family must retain ambiguity even *after*
the residue is revealed at the destination of one low. -/
theorem after_residue (adm : Admissible Q s C V lows y)
    (profit : 0 < gain (H.restrict i) J V lows y) :
    ∃ j, ¬ (V ⊔ View.copy (lows j).dest (lows j).res).center.Holds
      (lows j).dest (lows j).x := by
  by_contra! old
  have k := code_bound H i pf J red adm (fun j => (lows j).res)
    (fun j => (adm.low.holds j).map Q.res) old
  have pos := mul_pos (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n) : (0:ℝ) < n) profit
  simp [Nat.card_eq_fintype_card,ZMod.card] at k
  exact pos.not_ge k

#print axioms packed_card
#print axioms fresh_pack
#print axioms after_residue
end Orbit23
