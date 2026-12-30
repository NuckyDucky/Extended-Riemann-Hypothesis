import ChannelTight

/-! ## The comparison needed for a finite report ceiling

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

/-- Compare only the centered tensors of finite views. -/
def CenterLE (G : ColdPrice K) (J : ColdPrice (ZMod Q.q)) : Prop :=
  ∀ {E : Type} [Finite E] [Nonempty E] (V : View Plane E), J.center V ≤ G.center V

theorem of_reduction (red : IsReduction (H.global i) Q.res J) : CenterLE (H.restrict i) J := by
  intro E _ _ V
  rw [ColdPrice.restrict_center]
  exact reduction red V

theorem CenterLE.bound [Finite E] [Nonempty E] [Fintype ι] (order : CenterLE G J)
    (adm : Admissible Q s C V a y) (k : ℕ) (f : Words bits n → X) :
    seen Q s.m k bits G J V a y f ≤ price f n := by
  have low := low_geometry (V:=V) (a:=a) J (fun j => (adm.low.holds j).map Q.res)
  let z : E → Words bits n := tuple (fixed bits 0 le_rfl) k Q s.m y
  have high := copy_bound (J:=J) (V:=V.withLows a) f z
  change jointGain G J V a n (f ∘ z) ≤ _
  unfold jointGain price
  rw [div_right_comm (log _) (n:ℝ)]
  apply div_le_div_of_nonneg_right _ (by positivity)
  linear_combination high + low + order V + saving_nonneg a

lemma zero_admissible (Q : DigitPrime K) (s : Scale Q.q sa) (C n : ℕ) (V : View Plane E) :
    Admissible Q s C V (fun j : Empty => j.elim) (fun _ : Fin n => 0) := by
  refine ⟨?_,fun _ _ => WidthLE.zero,?_⟩
  · constructor
    · exact fun j => j.elim
    · rw [Fintype.sum_empty]; positivity
    · rw [Fintype.card_empty, Nat.cast_zero]; positivity
    all_goals exact fun j => j.elim
  · intro k _ A t ht i P hP
    rw [map_zero]
    exact A.pass_zero _ _

theorem force_order [NeZero n] (G : ColdPrice K) (J : ColdPrice (ZMod Q.q))
    (k m : ℕ) (f : Words bits n → X) {T : ℝ}
    (h : ∀ {E : Type} [Finite E] [Nonempty E] (V : View Plane E),
      seen Q m k bits G J V (fun j : Empty => j.elim) (fun _ : Fin n => 0) f ≤ T) :
    CenterLE G J := by
  intro E _ _ V
  by_contra! bad
  have d := sub_pos.mpr bad
  obtain ⟨t,ht⟩ := exists_nat_gt (T*n / (J.center V - G.center V))
  have high := (div_lt_iff₀ d).mp ht
  have low := h (V.pow t)
  rw [seen,jointGain,div_le_iff₀ (by exact_mod_cast NeZero.pos n), charge,
    Fintype.sum_empty,sub_zero] at low
  have mono : J.center (V.pow t) - G.center (V.pow t) ≤ T*n :=
    by
      refine le_trans ?_ low
      exact sub_le_sub (J.center_mono (fun _ _ _ rel => rel.1.1)) le_rfl
  rw [J.center_pow,G.center_pow] at mono
  linarith only [high,mono]

#print axioms of_reduction
#print axioms CenterLE.bound
#print axioms zero_admissible
#print axioms force_order
end OrbArithmetic.Channel
