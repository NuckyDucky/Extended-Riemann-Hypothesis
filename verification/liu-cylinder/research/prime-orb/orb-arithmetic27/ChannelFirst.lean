import ChannelSlope
import WidthBudget

/-! ## The original 277 test at its exact slope

Uses the OpenAI math plane and price API, revision
0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.
-/
noncomputable section
namespace OrbArithmetic.Channel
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

open OrbArithmetic.Thin
open OrbArithmetic.Radix (limit limit_eq)
open OrbArithmetic.Sectors (high mirror flipLow)
variable {G : ColdPrice K} {J : ColdPrice (ZMod Q.q)} {slots m : ℕ}
  {l l' : ℝ} {proj : E → X} {next : F → E}
  {B U : View Plane X} {u v : X → Fin n → ZMod (Q.q^slots)}
open OrbArithmetic.Cylinders OrbArithmetic.Signed
open OrbArithmetic.Spectrum
open OrbArithmetic.Radix (seen tuple)
variable {bits d k : ℕ}
variable {A : Type} [Field A] {H : ColdPrice A} {i : K →+* A}
open OrbArithmetic.Half (tilt)
attribute [local instance] Cylinders.p277 Cylinders.p139
variable {x e T : ℝ}

theorem order_of_first (paid : FirstBound Q s G J C e T) : CenterLE G J := by
  let x := effective (Q:=Q) s C e
  let b := capacityBits Q x
  let t : Choices 3 b 1 := fun _ _ _ => Cylinders.ordinary 3
  apply force_order G J (places Q x) s.m (first A277 A139 (Signed.pack 3 b) t) (T:=T)
  intro E _ _ V
  exact paid (zero_admissible Q s C 1 V) (fun _ _ => WidthLE.zero)

theorem cap_at (ord : CenterLE G J) (e : ℝ) :
    FirstBound Q s G J C e (firstCost 3 (capacityBits Q (effective (Q:=Q) s C e))) := by
  intro n _ E ι _ _ _ V a y adm _ x
  have h := ord.bound adm (places Q x)
    (first A277 A139 (Signed.pack 3 (capacityBits Q x)) (fun _ _ _ => Cylinders.ordinary 3))
  rw [first_price] at h
  exact h

def firstRate (K : Type) [Field K] [NumberField K] :=
  fraction 3 * (Module.finrank ℚ K:ℝ) / 100

lemma firstRate_pos (K : Type) [Field K] [NumberField K] : 0 < firstRate K :=
  div_pos (mul_pos (fraction_pos _) (by exact_mod_cast Module.finrank_pos)) (by norm_num)

lemma cost_upper (Q : DigitPrime K) (x : ℝ) :
    firstCost 3 (capacityBits Q x) ≤ firstRate K * max 0 x + bothCost 81 := by
  have p := firstRate_pos K
  have h₂ : 0 < log 2 := log_pos (by norm_num)
  by_cases hx : Q.C ≤ x
  · have le := (first_slope 3 hx).2
    rw [line,tilt] at le
    rw [max_eq_right (Q.C_pos.le.trans hx),firstRate]
    have t : rest 3 (capacityBits Q x) < bothCost 81 := (rest_bound ..).2
    linarith only [le,t]
  · have zero : capacityBits Q x = 0 := by
      have he : places Q x = 0 :=
        Nat.floor_eq_zero.mpr ((div_nonpos_of_nonpos_of_nonneg
          (sub_nonpos.mpr (not_le.mp hx).le) Q.c_pos.le).trans_lt one_pos)
      simp [capacityBits,he]
    rw [zero]
    have h : firstCost 3 0 = 0 := by simp [firstCost,room]
    rw [h,bothCost]
    positivity

theorem first_threshold (Q : DigitPrime K) (hq : 1000000 ≤ Q.q) (sa : ScaleParams)
    (G : ColdPrice K) (J : ColdPrice (ZMod Q.q)) :
    ∃ (C₀ : ℕ) (D : ℝ), ∀ C : ℕ, C₀ ≤ C → ∀ᶠ s in Scale.large Q.q sa,
      ∀ e T : ℝ, FirstBound Q s G J C e T →
      CenterLE G J ∧ (Q.C ≤ effective (Q:=Q) s C e →
        firstRate K * effective (Q:=Q) s C e - D < T) := by
  obtain ⟨C₀,L,h⟩ := lower Q hq sa G J
  refine ⟨C₀,rounding Q + L,fun C hc => ?_⟩
  filter_upwards [h C hc] with s hs
  obtain ⟨n,hn,atn⟩ := hs.exists
  have : NeZero n := ⟨hn.ne'⟩
  intro e T paid
  refine ⟨order_of_first paid,fun hx => ?_⟩
  let x := effective (Q:=Q) s C e
  have fit : overhead Q (places Q x) ≤ x := places_fit hx
  obtain ⟨E,_,_,ι,_,V,a,y,u⟩ := atn _ (fit.trans (min_le_right ..))
  have narrow : ∀ j z, WidthLE (y j z) (s.m * Q.c + e) := by
    intro j z
    refine (u.small j z).mono ?_
    rw [limit_eq]
    exact add_le_add le_rfl (fit.trans (min_le_left ..))
  have upper := paid u.adm narrow
  have bot := (slope_floor A277 A139 u hx (Signed.pack 3 _) (fun _ _ _ => Cylinders.ordinary 3)).1
  have le : firstRate K * x ≤ line Q 3 x := by
    unfold line firstRate tilt
    linarith only [(rest_bound 3 (capacityBits Q x)).1]
  exact lt_of_le_of_lt (sub_le_sub le le_rfl) (bot.trans_le upper)

#print axioms order_of_first
#print axioms cap_at
#print axioms firstRate_pos
#print axioms cost_upper
#print axioms first_threshold
end OrbArithmetic.Channel
