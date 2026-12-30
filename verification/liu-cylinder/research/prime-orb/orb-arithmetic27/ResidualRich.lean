import ResidualJoint
import ChannelRange

/-! ## One witness works before the receiver chooses its extension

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

variable {S : Type} [Fintype S] [Nonempty S] {R : ℕ} {ρ L : ℝ}
  [Fintype E] [Nonempty E] [Fintype ι] {U : View Plane E}

/-- Price and ambiguity on the very same realization. Every extension is
chosen after the data. One probability law covers all visible labels. -/
structure Rich (G : ColdPrice K) (J : ColdPrice (ZMod Q.q))
    (V : View Plane E) (a : ι → Low Q E) (n : ℕ) (ρ L : ℝ) (z : E → S) : Prop where
  onto : Function.Surjective z
  lower : ∀ (X : Type) (f : S → X), price f n - L ≤ jointGain G J V a n (f ∘ z)
  cover : ∀ (U : View Plane E) (B : ℝ), Extension G J V a n B U →
    Heavy (block (key U) z) (ρ * factor n (L+B)) ∧
    Fractional (block (key U) z) (ρ * factor n (L+B))

theorem large (S : Type) [Fintype S] (hρ : 1 < ρ) :
    ∃ R : ℕ, 0 < R ∧ (Fintype.card S:ℝ)^2 ≤ (ρ-1)*R := by
  have h : 0 < ρ-1 := by linarith
  obtain ⟨r,hr⟩ := exists_nat_gt ((Fintype.card S:ℝ)^2/(ρ-1))
  refine ⟨r,Nat.cast_pos.mp (lt_of_le_of_lt (by positivity) hr),?_⟩
  rw [mul_comm]
  exact (div_lt_iff₀ h).mp hr |>.le

theorem amplify (hn : 0 < n) (hρ : 1 < ρ)
    (hR : 0 < R) (size : (Fintype.card S:ℝ)^2 ≤ (ρ-1)*R)
    (ans : E → S × Fin (R+1)) (onto : Function.Surjective ans)
    (hp : ∀ (X : Type) (f : S × Fin (R+1) → X),
      price f n - L ≤ jointGain G J V a n (f ∘ ans)) :
    Rich G J V a n ρ L (Prod.fst ∘ ans) := by
  have left : Function.Surjective (Prod.fst : S × Fin (R+1) → S) := fun s => ⟨(s,0),rfl⟩
  refine ⟨left.comp onto,fun X f => ?_,fun U B ext => ?_⟩
  · have lo := hp X (f ∘ Prod.fst)
    rwa [price_comp f left,Function.comp_assoc] at lo
  · have h := ext.weighted hn hR size ans onto hp
    exact ⟨h,h.simultaneous (mul_nonneg (by linarith) (factor_pos ..).le)⟩

#print axioms large
#print axioms amplify
end OrbArithmetic.Residual
