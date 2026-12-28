import TowerMove

/-! ## Collection at any later place with original payment

Uses the Prime Orb arithmetic library and OpenAI math revision
0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.
-/
noncomputable section
namespace OrbArithmetic.Tower
open FieldTarget Filter NumberField Real
open OAI.NumberTheory.ExtendedRiemannHypothesis
open Primes DigitSum Resonance Birth
open OAI.NumberTheory.Transcendence.Tensor (Plane)
set_option maxHeartbeats 900000
set_option maxRecDepth 5000
set_option linter.concreteInstances false
variable {K : Type} [Field K] [NumberField K] {sa : ScaleParams}
variable {Q : DigitPrime K} {s : Scale Q.q sa} {H : ColdPrice K} {J : ColdPrice (ZMod Q.q)}
open OrbArithmetic.Thin

open OrbArithmetic.Half (Frame)
open private Half.payment Half.collect from WingFlex
variable {D n j : ℕ} {d : Digit s} {r : ReadFrame} {pr : Prec d}
variable {E F : Type}
variable [ReadKnowledge] [Finite E] [Nonempty E] [Finite F] [Nonempty F]
variable {W : View Plane F}
variable {o z : Fin n → F → 𝓞 K}

private lemma collect_layer (hr : Frame s r) (hs : Half.Sat Q J D pr.τ r.F W o)
    (V : View Plane E) (w : Fin n → E → 𝓞 K) :
    J.readCost V (residue Q j w) r.F + n * Half.payment Q D pr ≤
      J.readCost (V.prod W)
        (residue Q (j + 1) (fun i t => w i t.1 + Q.β j * o i t.2)) r.F := by
  -- Exact sequence on vectors
  let f := (Q.layer j).compLeft (Fin n)
  let g := (Q.trunc (Nat.le_succ j)).toAddMonoidHom.compLeft (Fin n)
  have hf : Function.Injective f := (Q.layer_injective _).comp_left
  have hg : Function.Surjective g := (Q.trunc_surjective (Nat.le_succ j)).comp_left
  have hex : Function.Exact f g := by
    intro x
    constructor
    · intro hx
      choose a ha using fun i => (Q.layer_exact j (x i)).mp (congrFun hx i)
      exact ⟨a, funext ha⟩
    · rintro ⟨a, rfl⟩
      exact funext fun i => (Q.layer_exact j).apply_apply_eq_zero (a i)
  -- Express the reads in this language.
  let x := residue Q (j + 1) w
  let y t i := Q.res (o i t)
  have shallow : residue Q j w = g ∘ x :=
    funext fun _ => funext fun _ => (Q.trunc_red (Nat.le_succ j) _).symm
  have deep : residue Q (j + 1) (fun i (t : E × F) => w i t.1 + Q.β j * o i t.2) =
      fun t => x t.1 + f (y t.2) := by
    funext t i
    rw [residue, map_add, ← Q.layer_res]
    rfl
  rw [shallow, deep]
  obtain ⟨u, hu⟩ := exists_carry_readCost_le hf hg hex V W x y r.shares J
  exact le_trans (add_le_add le_rfl (Half.collect hr hs _ u)) hu

lemma collect_move (hj : d.j ≤ j) (hr : Frame s r) (hs : Half.Sat Q J D pr.τ r.F W o)
    (hp : ∀ i, W.Knows Q.q (fun t => Q.red s.N (z i t - Q.β d.j * o i t)) r.F)
    (V : View Plane E) (w : Fin n → E → 𝓞 K) :
    J.readCost V (residue Q j w) r.F + n * Half.payment Q D pr ≤
      J.readCost (V.prod W)
        (residue Q (j+1) (fun i t => w i t.1 + Q.quot j d.j * z i t.2)) r.F := by
  refine (collect_layer hr hs V w).trans (J.readCost_eq_of_sub_valid ?_).ge
  apply View.Knows.valid (q := Q.q)
  apply View.Knows.pi
  intro i
  have hi := peel d.lt hj (hp i)
  have hprod : W.comap Prod.snd ≤ (V.prod W).center :=
    le_sup_right.trans le_sup_left
  apply (hi.comap_of_le _ hprod).congr
  intro t
  simp only [Function.comp_apply, Pi.sub_apply, residue, ← map_sub, add_sub_add_left_eq_sub]

#print axioms collect_move
end OrbArithmetic.Tower
