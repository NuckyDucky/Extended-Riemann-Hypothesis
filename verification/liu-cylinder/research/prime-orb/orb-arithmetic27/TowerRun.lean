import TowerPrefix

/-! ## The full shifted reading with bounded final credit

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

open OrbArithmetic.Radix (limit)
open OrbArithmetic.Half (Frame)
variable {D : ℕ} {r : ReadFrame} {X : Type} [Finite X] [Nonempty X] {n : ℕ}

variable {slots Δ : ℕ} {M : ℝ} {hm : 0 ≤ M}
attribute [local instance] readKnowledge

def mass (Q : DigitPrime K) (s : Scale Q.q sa) (Δ : ℕ) :=
  s.N * standard s + Δ * unitCost Q s

/-- The remaining original digits each occur exactly once, shifted by Δ. -/
theorem run [FiniteRead]
    (hr : Frame s r) (bound : overhead Q slots ≤ available Q s Δ)
    (firstDigit : Payer Q H J D (fixed 0 M hm) (source s) r.F n (unitCost Q s))
    (regulars : ∀ d : Digit s, Payer Q H J D (fixed 0 M hm) d r.F n (standard s))
    (B : View Plane X) (u : X → Fin n → ZMod (Q.q^slots)) (held : ∀ t ∈ r.anchors, B.Has t u) :
    Reach (base Q s M Δ) slots Q s H J D r n (s.N+Δ)
      (2 + Δ * delta s s.m) (mass Q s Δ) B u := by
  have full (i : ℕ) (hi : s.m ≤ i) (he : i ≤ s.N) :
      Reach (base Q s M Δ) slots Q s H J D r n (i+Δ)
        (credit s.N i + Δ * delta s s.m) (i * standard s + Δ * unitCost Q s) B u := by
    induction i,hi using Nat.le_induction with
    | base => exact prefix_steps hr bound firstDigit B u held
    | succ i hi ih =>
      let d : Digit s := ⟨i,hi,he⟩
      have c : credit s.N d.j ≤ credit s.N i + Δ * delta s s.m :=
        le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (credit_bound s).1)
      have g := (ih (Nat.le_of_lt he)).pay hr (Nat.le_add_right _ Δ) le_rfl c (regulars d)
      rw [show d.j = i from rfl,show credit s.N i + Δ * delta s s.m + delta s i =
        credit s.N (i+1) + Δ * delta s s.m by unfold delta;ring,
        show (i:ℝ) * standard s + Δ * unitCost Q s + standard s =
          ((i+1:ℕ):ℝ) * standard s + Δ * unitCost Q s by push_cast;ring,
        show i+Δ+1=i+1+Δ by omega] at g
      exact g
  simpa only [credit_end,mass] using full s.N s.m_le_N le_rfl

lemma end_bound (h : Δ ≤ s.m^2) :
    2 + Δ * delta s s.m ≤ 3 := by
  have c := credit_bound s
  have u : (Δ:ℝ) ≤ (s.m:ℝ)^2 := by exact_mod_cast h
  linarith only [(mul_le_mul_of_nonneg_right u c.1).trans c.2]

#print axioms run
#print axioms end_bound
end OrbArithmetic.Tower
