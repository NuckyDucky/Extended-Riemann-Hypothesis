import SpanLabel
import ChannelSlope

/-! ## Simultaneous lower bound with independent widths

Uses the OpenAI math plane and price API, revision
0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.
-/
noncomputable section
namespace OrbArithmetic.Span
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
open OrbArithmetic.Channel
open OrbArithmetic.Sectors (tops)
open OrbArithmetic.Half (tilt)
open OrbArithmetic.Spectrum

def Room (Q : DigitPrime K) (s : Scale Q.q sa) (G : ColdPrice K)
    (J : ColdPrice (ZMod Q.q)) (I n : ℕ) (L R : ℝ) : Prop :=
  ∀ C : ℕ, I ≤ C → ∀ slots : ℕ, overhead Q slots ≤ R →
    ∃ (E : Type) (_ : Finite E) (_ : Nonempty E) (ι : Type) (_ : Fintype ι)
      (V : View Plane E) (a : ι → Low Q E) (y : Fin n → E → 𝓞 K),
      Allowed Q s C (overhead Q slots) V a y ∧ ∃ D : ℕ, Universal Q s G J D slots L V a y

theorem lower (Q : DigitPrime K) (hq : 1000000 ≤ Q.q)
    (G : ColdPrice K) (J : ColdPrice (ZMod Q.q)) :
    ∃ (I : ℕ) (L : ℝ), ∀ᶠ z in Varying.horizon Q.q, ∀ᶠ n : ℕ in atTop,
      0 < n ∧ Room Q z.2 G J I n L (available Q z.2) := by
  obtain ⟨I,L,h⟩ := Span.labels Q hq G J
  refine ⟨I,L,?_⟩
  filter_upwards [h] with z hs
  let s := z.2
  filter_upwards [hs] with n hn
  refine ⟨hn.1,fun C hc slots room => ?_⟩
  obtain ⟨E,_,_,ι,_,V,a,y,ans,adm,small,hval,onto,lo⟩ := hn.2 C hc slots room _ id
  have eq : tops Q s.m slots y = ans := funext fun e => funext fun i => hval i e
  subst ans
  obtain ⟨D,ok⟩ := adm.admissible
  exact ⟨E,inferInstance,inferInstance,ι,inferInstance,V,a,y,adm,D,ok,small,onto,lo⟩

variable {x : ℝ}

theorem floor_price [Finite E] [Fintype ι] [NeZero n]
    (h : Universal Q s G J C (places Q x) l V a y) (hx : Q.C ≤ x) :
    tilt K x - (rounding Q+l) < gain G J V a y := by
  have read := (h.read le_rfl (bits_fit Q x)).2 _ id
  have count : price (id : Cylinders.Words (capacityBits Q x) n → _) n =
      bothCost (capacityBits Q x) := by
    unfold price bothCost
    rw [Set.range_id, Nat.card_univ,Nat.card_eq_fintype_card,Fintype.card_fun,
      Fintype.card_fin,ZMod.card,Nat.cast_pow,Nat.cast_pow,log_pow,log_pow,
      mul_div_cancel_left₀ _ (by exact_mod_cast (NeZero.pos n).ne' : (n:ℝ) ≠ 0)]
    norm_num
  rw [count] at read
  rw [← sub_sub]
  refine ((sub_lt_sub_right (both_slope (Q:=Q) hx).1 l).trans_le read).trans_le ?_
  unfold Radix.seen jointGain gain
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine sub_le_sub (sub_le_sub (J.center_mono ?_) le_rfl) le_rfl
  intro u i j h
  exact ⟨h.1,fun hu => funext fun k => congrArg (Radix.decode (fixed (capacityBits Q x) 0 le_rfl)
    (places Q x) Q s.m) (congrFun (h.2 hu) k)⟩

#print axioms lower
#print axioms floor_price
end OrbArithmetic.Span
