import ResidualMass

/-! ## Every weighting leaves a large mass of indistinguishable answers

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

variable {S : Type} [Fintype S] [Nonempty S] {R : ℕ} {ρ B L : ℝ}
  [Finite E] [Nonempty E] [Fintype ι] {U : View Plane E}

def Heavy (F : E → Set S) (D : ℝ) : Prop :=
  ∀ w ∈ laws S, ∃ e, 1 ≤ D * mass (F e) w

theorem Extension.weighted (h : Extension G J V a n B U) (hn : 0 < n)
    (hR : 0 < R) (size : (Fintype.card S:ℝ)^2 ≤ (ρ-1)*R)
    (ans : E → S × Fin (R+1)) (onto : Function.Surjective ans)
    (hp : ∀ (X : Type) (f : S × Fin (R+1) → X),
      price f n - L ≤ jointGain G J V a n (f ∘ ans)) :
    Heavy (block (key U) (Prod.fst ∘ ans)) (ρ * factor n (L+B)) := by
  intro w hw
  let z := Prod.fst ∘ ans
  have hz : Function.Surjective z :=
    Function.Surjective.comp (fun s => ⟨(s,0),rfl⟩) onto
  obtain ⟨e,he,better⟩ := largest hw (key U) hz
  let p := mass (block (key U) z e) w
  have hp₀ : 0 ≤ p := Finset.sum_nonneg fun s _ => hw.1 s
  have u : (Fintype.card S:ℝ) ≤ (ρ-1)*R * p := by
    calc
      _ ≤ (Fintype.card S:ℝ)^2 * p := by
        change 1 ≤ (Fintype.card S:ℝ)*p at he
        linear_combination (Fintype.card S:ℝ) * he
      _ ≤ _ := mul_le_mul_of_nonneg_right size hp₀
  obtain ⟨pos,cap,total,part⟩ := copies_bounds hw R
  obtain ⟨v,hv⟩ := h.copies hn ans hp _ pos cap
  refine ⟨e,le_of_mul_le_mul_left ?_ (show 0 < (R:ℝ) by exact_mod_cast hR)⟩
  rw [mul_one]
  refine total.trans (hv.trans ?_)
  calc
    _ ≤ factor n (L+B) * (R*p + Fintype.card S) := by
      apply mul_le_mul_of_nonneg_left _ (factor_pos ..).le
      exact (part _).trans (add_le_add (mul_le_mul_of_nonneg_left (better v) (Nat.cast_nonneg R)) le_rfl)
    _ ≤ _ := by
      change _ ≤ (R:ℝ) * (ρ * factor n (L+B) * p)
      have hf := factor_pos n (L+B)
      linear_combination factor n (L+B) * u

#print axioms Extension.weighted
end OrbArithmetic.Residual
