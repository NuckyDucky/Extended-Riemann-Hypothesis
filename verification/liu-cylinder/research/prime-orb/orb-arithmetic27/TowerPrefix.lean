import TowerSupply

/-! ## The extra places before the terminal digits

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

variable {slots j Δ : ℕ} {c mass cost M : ℝ} {hm : 0 ≤ M} {d : Digit s}
variable {B : View Plane X} {u : X → Fin n → ZMod (Q.q^slots)}

def base (Q : DigitPrime K) (s : Scale Q.q sa) (M : ℝ) (Δ : ℕ) :=
  ((s.N+Δ:ℕ):ℝ)*Q.c + M + 2*Q.C

def available (Q : DigitPrime K) (s : Scale Q.q sa) (Δ : ℕ) :=
  (((s.N+Δ:ℕ):ℝ)-s.m)*Q.c

attribute [local instance] readKnowledge

omit [Nonempty X] in
lemma Reach.pay
    (reach : Reach (base Q s M Δ) slots Q s H J D r n j c mass B u)
    (hr : Frame s r) (hj : d.j ≤ j) (hΔ : j ≤ d.j+Δ)
    (hc : credit s.N d.j ≤ c)
    (digit : Payer Q H J D (fixed 0 M hm) d r.F n cost) :
    Reach (base Q s M Δ) slots Q s H J D r n (j+1) (c+delta s d.j) (mass+cost) B u := by
  obtain ⟨pr,w,fit,E,_,_,ι,_,V,a,o,z,p,low⟩ := digit
  refine reach.step hr hj ?_ hc fit p low
  have e : (j:ℝ) ≤ (d.j:ℝ)+Δ := by exact_mod_cast hΔ
  unfold base
  push_cast
  linear_combination mul_le_mul_of_nonneg_right e Q.c_pos.le

/-- Repeat the least significant usable pulse in the new positions.
Only those positions consume the finer budget. -/
theorem prefix_steps [FiniteRead]
    (hr : Frame s r) (bound : overhead Q slots ≤ available Q s Δ)
    (firstDigit : Payer Q H J D (fixed 0 M hm) (source s) r.F n (unitCost Q s))
    (B : View Plane X) (u : X → Fin n → ZMod (Q.q^slots)) (held : ∀ t ∈ r.anchors, B.Has t u) :
    Reach (base Q s M Δ) slots Q s H J D r n (s.m + Δ)
      (credit s.N s.m + Δ * delta s s.m) (s.m * standard s + Δ * unitCost Q s) B u := by
  have h := Q.c_pos
  have hp := Q.C_pos
  have fit : limit slots Q s.m ≤ base Q s M Δ := by
    rw [Radix.limit_eq]
    unfold base
    unfold available at bound
    linarith only [bound,hm,hp]
  have hi : s.N*Q.c ≤ base Q s M Δ := by
    unfold base
    push_cast
    linarith only [hm,hp,mul_nonneg (Nat.cast_nonneg Δ) h.le]
  have aux (k : ℕ) (hk : k ≤ Δ) :
      Reach (base Q s M Δ) slots Q s H J D r n (s.m + k)
        (credit s.N s.m + k * delta s s.m) (s.m * standard s + k * unitCost Q s) B u := by
    induction k with
    | zero => simpa using (start (D:=D) (H:=H) (J:=J) _ slots hr hi fit B u held)
    | succ k ih =>
      have c : credit s.N (source s).j ≤ credit s.N s.m + k * delta s s.m :=
        le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (credit_bound s).1)
      have g := (ih (Nat.le_of_lt hk)).pay hr (Nat.le_add_right _ k)
        (Nat.add_le_add_left (Nat.le_of_lt hk) s.m) c firstDigit
      simp only [source] at g
      simpa only [Nat.add_succ,Nat.cast_succ,add_mul,one_mul,add_assoc] using g
  exact aux Δ le_rfl

#print axioms Reach.pay
#print axioms prefix_steps
end OrbArithmetic.Tower
