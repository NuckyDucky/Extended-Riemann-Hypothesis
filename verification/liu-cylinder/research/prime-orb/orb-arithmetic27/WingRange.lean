import WingDouble
import WidthLinearBudget

/-! ## An optimal slope at the exact block length

Uses the OpenAI math plane and price API, revision
0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.
-/
noncomputable section
namespace OrbArithmetic.Half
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
variable {m slots : ℕ} {p : Plan} {D D' : Cell} {r t : ReadFrame}

open OrbArithmetic.Radix (limit limit_eq decode complete)
open OrbArithmetic.Sectors
open FieldTarget.WordTrial (rate rate_lower)
attribute [local instance] readKnowledge
variable {G : ColdPrice K} {J : ColdPrice (ZMod Q.q)}
  {I bits : ℕ} {M loss : ℝ} {hm : 0 ≤ M}

open OrbArithmetic.Spectrum OrbArithmetic.Cylinders Signed
variable {x : ℝ}

lemma high_trunc {l : ℕ} (h : l ≤ slots) (x : 𝓞 K) :
    Q.trunc h (high Q m slots x) = high Q m l x := by
  have hj := Nat.add_le_add_left h m
  have e : Q.red (m+l) x = ((Q.red (m+slots) x).val : ZMod (Q.q^(m+l))) := by
    rw [← Q.trunc_red hj, ← map_natCast (Q.trunc hj), ZMod.natCast_zmod_val]
  unfold high
  rw [map_natCast,e,ZMod.val_natCast,pow_add Q.q m l,Nat.mod_mul_right_div_self,ZMod.natCast_mod]

lemma more [Finite E] [Fintype ι] {l : ℕ} (h : l ≤ slots) :
    jointGain G J V a n (tops Q m l y) ≤ jointGain G J V a n (tops Q m slots y) := by
  unfold jointGain
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine sub_le_sub (sub_le_sub (J.center_mono ?_) le_rfl) le_rfl
  intro u e e' rel
  refine ⟨rel.1,fun hu => funext fun j => ?_⟩
  simpa only [tops, high_trunc] using congrArg (Q.trunc h) (congrFun (rel.2 hu) j)

def tilt (K : Type) [Field K] [NumberField K] (x : ℝ) : ℝ := (Module.finrank ℚ K:ℝ)*x/100

theorem lower (Q : DigitPrime K) (hq : 1000000 ≤ Q.q) (sa : ScaleParams)
    (G : ColdPrice K) (J : ColdPrice (ZMod Q.q)) :
    ∃ (C₀ : ℕ) (L : ℝ), ∀ C : ℕ, C₀ ≤ C →
    ∀ᶠ s in Scale.large Q.q sa, ∀ᶠ n : ℕ in atTop, 0 < n ∧
    ∀ x : ℝ, Q.C + log 2 ≤ x → x ≤ C * √(log s.m) →
    ∃ (E : Type) (_ : Finite E) (_ : Nonempty E) (ι : Type) (_ : Fintype ι)
      (V : View Plane E) (a : ι → Low Q E) (y : Fin n → E → 𝓞 K),
      Admissible Q s C V a y ∧
      (∀ j l, WidthLE (y j l) (s.m * Q.c + x)) ∧
      Displays Q s G J n x (tilt K x - L) V a y ∧
      tilt K x - L < gain G J V a y := by
  obtain ⟨C₀,loss,h⟩ := double_width Q hq sa G J
  refine ⟨C₀,loss + ((Module.finrank ℚ K:ℝ)*(Q.C + log 2) + log Q.q + 2*log 2)/100,
    fun C hc => ?_⟩
  filter_upwards [h,room_eventually Q sa C] with s hs room
  filter_upwards [hs] with n hn
  have : NeZero n := ⟨hn.1.ne'⟩
  refine ⟨hn.1,fun x hx hi => ?_⟩
  have he := places_fit (Q:=Q) (x:=x-log 2) (by linarith)
  have fit := (le_sub_iff_add_le.mp he).trans hi
  have lb := log_nonneg (by norm_num : (1:ℝ) ≤ 2)
  have sh := he.trans ((sub_le_self x lb).trans (hi.trans room))
  obtain ⟨E,_,_,ι,_,V,a,y,adm,small,_,lo⟩ := hn.2 C hc _ _ sh fit (bits_fit Q (x-log 2))
  have hle : places Q (x - log 2) ≤ places Q x :=
    Nat.floor_mono (div_le_div_of_nonneg_right (sub_le_sub (sub_le_self x lb) le_rfl) Q.c_pos.le)
  have low := lo.trans (more hle)
  have p := lower_bits Q (x-log 2)
  refine ⟨E,inferInstance,inferInstance,ι,inferInstance,V,a,y,adm,fun j l =>
    (small j l).mono (add_le_add le_rfl (le_sub_iff_add_le.mp he)),reports low
      (by unfold tilt; linarith only [p]),?_⟩
  refine lt_of_lt_of_le (lt_of_lt_of_le (by unfold tilt; linarith only [p,lb]) low) ?_
  unfold jointGain gain
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine sub_le_sub (sub_le_sub (J.center_mono ?_) le_rfl) le_rfl
  intro u l l' rel
  exact ⟨rel.1,fun hu => funext fun j => congrArg _ (congrFun (rel.2 hu) j)⟩

#print axioms high_trunc
#print axioms more
#print axioms lower
end OrbArithmetic.Half
