import RayAnchor

/-! ## A pointwise estimate with one unit of delay in its only inductive input -/
noncomputable section
namespace OrbArithmetic.Sharp
open Filter Real Finset MeasureTheory
open OAI.NumberTheory.ExtendedRiemannHypothesis Primes
open scoped Classical Topology
set_option maxHeartbeats 900000
set_option maxRecDepth 6000
set_option linter.concreteInstances false

open Points NumberField

variable {K : Type} [Field K] [NumberField K]
variable {P N : ℕ} {h T R A Z c U : ℝ}

def fee (K : Type) [Field K] [NumberField K] (U c : ℝ) :=
  (U + (Module.finrank ℚ K + 1)) / c

lemma fee_le (K : Type) [Field K] [NumberField K] (hc : 0 < c) (hZ : 1 ≤ Z) {e : ℝ} (he : 0 ≤ e) (U : ℝ) :
    size K c e (U*Z*e) ≤ fee K U c * Z * e := by
  have h := le_mul_of_one_le_left he hZ
  have b : 0 ≤ (Module.finrank ℚ K:ℝ)+1 := by positivity
  rw [size,fee,div_le_iff₀ hc]
  calc
    _ ≤ U*Z*e + (Module.finrank ℚ K + 1)*(Z*e) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left h b)
    _ = _ := by field_simp

lemma absorb (s : Late h T) (hp : 100 ≤ P) (hZ : 1 ≤ Z) (hc : 0 < c)
    (room : 5*fee K U c + 1 ≤ T) :
    5*T^2*size K c (loss P T) (U*Z*loss P T) + loss 44 T ≤ Z * envelope (P+3) T := by
  have z := zero_lt_one.trans_le hZ
  have e := loss_pos P s.st
  have l : loss 44 T ≤ Z * (T^2*loss P T) :=
    (loss_le (by omega : 44 ≤ P) s.one).trans
      ((le_mul_of_one_le_left e.le (one_le_pow₀ s.one)).trans
        (le_mul_of_one_le_left (by positivity) hZ))
  rw [env_large _ s.one]
  calc
    _ ≤ 5*T^2*(fee K U c * Z * loss P T) + Z*(T^2*loss P T) :=
      add_le_add (mul_le_mul_of_nonneg_left (fee_le K hc hZ e.le _) (by positivity)) l
    _ = (5*fee K U c + 1)*(Z*(T^2*loss P T)) := by ring
    _ ≤ T*(Z*(T^2*loss P T)) := mul_le_mul_of_nonneg_right room (by positivity)
    _ = _ := by rw [loss,loss,pow_add];ring

def windowRate (K : Type) [Field K] [NumberField K] (P : ℕ) (h Z T : ℝ) : Prop :=
  ∀ g : Gal(K/ℚ), |inc (ordinary g) T h - center K h| ≤ Z * envelope P T

variable [IsGalois ℚ K]

theorem delayed (Q : DigitPrime K) (hq : 1000000 ≤ Q.q) :
    ∃ M : ℕ, 100 ≤ M ∧ ∀ᶠ T : ℝ in atTop, ∀ Z : ℝ, 1 ≤ Z →
      earlier K M (log Q.q) Z T → windowRate K M (log Q.q) Z T := by
  let h := log Q.q
  have hh : 1 ≤ h := h_one Q hq
  obtain ⟨P,W,hp,hw,cap⟩ := transfer Q hq
  let R := 4*W+h
  have r : h ≤ R := by unfold R;linarith only [hw]
  have r0 := zero_lt_one.trans_le (hh.trans r)
  obtain ⟨N,A,d⟩ := choose_width (zero_lt_one.trans_le hh) r0
  obtain ⟨X,ok⟩ := eventually_atTop.1 (parity_lower K)
  refine ⟨P+3,by omega,?_⟩
  filter_upwards [late hh,tendsto_log_atTop.eventually (eventually_ge_atTop A),
    cap R r0.le,eventually_ge_atTop (X+R+A),
    eventually_ge_atTop (5*fee K (expense K N R A) (gain N)+1)] with T s al ctrl x room Z z past g
  have enough : valid K (T-R-A) := fun v hv => ok v (by linarith only [x,hv])
  have ref := anchor s d (by omega : 1 ≤ P) al enough z past
  have e := loss_pos P s.st
  have pay := mul_nonneg (mul_nonneg (expense_nn (K := K) (N := N) (R := R) d.ap.le)
    (zero_le_one.trans z)) e.le
  have wide : 4*W < R := by unfold R; linarith only [hh]
  exact (pointwise s (d.base s al) (by linarith only [d.wide,al,r0]) r e pay hw wide
    ctrl ref g).trans (absorb s hp z d.gp room)

#print axioms fee_le
#print axioms absorb
#print axioms delayed
end OrbArithmetic.Sharp
