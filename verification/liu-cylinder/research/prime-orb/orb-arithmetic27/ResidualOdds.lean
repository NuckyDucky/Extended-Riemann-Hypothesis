import ResidualShift
import ResidualPlan

/-! ## Exact conversion between probability of recovery and message count

Uses the OpenAI math plane and price API, revision
0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.
-/
noncomputable section
namespace OrbArithmetic.Residual
open Filter Real NumberField FieldTarget MeasureTheory
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.ExtendedRiemannHypothesis
open Primes Activation Activation.Extraction
open OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror (reflY reflY_zero reflY_one reflY_symm reflY_reflY reflY_eq)
open scoped Classical RealInnerProductSpace Topology
set_option linter.concreteInstances false
set_option maxRecDepth 5000
set_option maxHeartbeats 950000

variable {K : Type} [Field K] [NumberField K] {Q : DigitPrime K} {sa : ScaleParams}
  {s : Scale Q.q sa} {E ι X : Type} {n C : ℕ} {V : View Plane E}
  {a : ι → Low Q E} {y : Fin n → E → 𝓞 K}

variable {F κ : Type} {W : View Plane F} {b : κ → Low Q F} {z : Fin n → F → 𝓞 K}

open OrbArithmetic.Channel
variable {T Y : Type} {G : ColdPrice K} {J : ColdPrice (ZMod Q.q)}

variable {S : Type} {g : E → Y} {z : E → S} {M H : ℕ} {α : ℝ}

def effective (M : ℕ) (α : ℝ) := ⌊(M:ℝ) / α⌋₊

theorem effective_iff (ha : 0 < α) : H ≤ effective M α ↔ α * H ≤ M := by
  rw [effective,Nat.le_floor_iff (by positivity),le_div_iff₀ ha,mul_comm]

theorem le_effective (ha : 0 < α) (ha' : α ≤ 1) (M : ℕ) : M ≤ effective M α :=
  (effective_iff ha).mpr (mul_le_of_le_one_left (by positivity) ha')

theorem chance_iff [Finite E] (hm : 0 < M) (ha : 0 < α) (ha' : α ≤ 1) :
    Chance g z M α ↔ ∀ b, α * Nat.card (fibre g z b) ≤ M := by
  refine ⟨fun h => h.count,fun h => ?_⟩
  obtain ⟨c,hc⟩ := encode g z (M:=effective M α) (fun b => (effective_iff ha).mpr (h b))
  exact randomize hm (le_effective ha ha' M) ((effective_iff ha).mp le_rfl) c hc

variable {I : Type} {u : S → I} {f : S → T}

def Reliable (z : E → S) (g : E → Y) (u : S → I) (f : S → T) (M : ℕ) (α : ℝ) : Prop :=
  (∀ e e', g e = g e' → u (z e) = u (z e')) ∧
  Chance (fun e => (g e,f (z e))) z M α

theorem reliable_iff [Finite E] (hm : 0 < M) (ha : 0 < α) (ha' : α ≤ 1) :
    Reliable z g u f M α ↔ Nonempty (Plan z g u f (effective M α)) := by
  constructor
  · rintro ⟨held,ch⟩
    obtain ⟨c,hc⟩ := encode (fun e => (g e,f (z e))) z
      (M:=effective M α) (fun b => (effective_iff ha).mpr (ch.count b))
    exact ⟨c,held,fun x y hg hf => hc x y (Prod.ext hg hf)⟩
  · rintro ⟨p⟩
    exact ⟨p.kept,randomize hm (le_effective ha ha' M) ((effective_iff ha).mp le_rfl)
      p.send (fun x y h => p.finish x y (congrArg Prod.fst h) (congrArg Prod.snd h))⟩

#print axioms effective_iff
#print axioms le_effective
#print axioms chance_iff
#print axioms reliable_iff
end OrbArithmetic.Residual
