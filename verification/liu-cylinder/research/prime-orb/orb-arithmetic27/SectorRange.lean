import SectorBits

/-! ## The full paired display on one common algebraic sum

Uses the OpenAI math plane and price API, revision
0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.
-/
noncomputable section
namespace OrbArithmetic.Sectors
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

open OrbArithmetic.Radix
open FieldTarget.WordTrial (rate rate_lower)
attribute [local instance] readKnowledge
variable {G : ColdPrice K} {J : ColdPrice (ZMod Q.q)}
  {I bits : ℕ} {M loss : ℝ} {hm : 0 ≤ M}

open OrbArithmetic.Spectrum OrbArithmetic.Cylinders Signed
variable {x : ℝ}

def Displays (Q : DigitPrime K) (s : Scale Q.q sa) (G : ColdPrice K)
    (J : ColdPrice (ZMod Q.q)) (n : ℕ) (x price : ℝ) {E ι : Type} [Finite E]
    [Fintype ι] (V : View Plane E) (a : ι → Low Q E) (y : Fin n → E → 𝓞 K) : Prop :=
  let slots := places Q x
  let bits := capacityBits Q x
  ∀ (P R : Type) [Field P] [Field R] [IsAlgClosed P] [IsAlgClosed R]
    [CharP P 277] [CharP R 139] {d : ℕ} (e : Packing d bits) (t : Choices d bits n),
    let pre := seen Q s.m slots bits G J V a y (before P R e t)
    let both := seen Q s.m slots bits G J V a y (totals P R e t)
    pre = both ∧ both = gain G J V a (codes (fixed bits 0 le_rfl) slots Q s.m y) ∧ price < both

lemma reports [Finite E] [Nonempty E] [Fintype ι] [NeZero n] {R₀ : ℝ}
    (h : R₀ ≤ jointGain G J V a n (tops Q s.m (places Q x) y))
    {price : ℝ} (hp : price + log 2/100 < R₀) :
    Displays Q s G J n x price V a y := by
  intro P R _ _ _ _ _ _ d e t pre both
  have fst : pre = _ := seen_eq (m:=s.m) (Q:=Q) (G:=G) (J:=J)
    (V:=V) (a:=a) (y:=y) (slots:=places Q x) _ (access P R e t)
  have snd : both = _ := seen_eq (m:=s.m) (Q:=Q) (G:=G) (J:=J)
    (V:=V) (a:=a) (y:=y) (slots:=places Q x) _ (Cylinders.injective P R e t)
  refine ⟨fst.trans snd.symm,snd,?_⟩
  exact lt_of_lt_of_le (lt_sub_iff_add_lt.mpr (hp.trans_le h))
    (compression (upper_bits Q x) _ (Cylinders.injective P R e t))

theorem double_range (Q : DigitPrime K) (hq : 1000000 ≤ Q.q) (sa : ScaleParams)
    (G : ColdPrice K) (J : ColdPrice (ZMod Q.q)) :
    ∃ (C₀ : ℕ) (L : ℝ), ∀ C : ℕ, C₀ ≤ C →
    ∀ᶠ s in Scale.large Q.q sa, ∀ᶠ n : ℕ in atTop, 0 < n ∧
    ∀ x : ℝ, Q.C + log 2 ≤ x → x ≤ C * √(log s.m) →
    ∃ (E : Type) (_ : Finite E) (_ : Nonempty E) (ι : Type) (_ : Fintype ι)
      (V : View Plane E) (a : ι → Low Q E) (y : Fin n → E → 𝓞 K),
      Admissible Q s C V a y ∧
      (∀ j l, WidthLE (y j l) (s.m * Q.c + x)) ∧
      Displays Q s G J n (x-log 2) (2 * Radix.slope * amount Q (x-log 2) - L) V a y ∧
      2 * Radix.slope * amount Q (x-log 2) - L < gain G J V a y := by
  obtain ⟨C₀,loss,h⟩ := double_width Q hq sa G J
  refine ⟨C₀,loss + log 2 / 100,fun C hc => ?_⟩
  filter_upwards [h,room_eventually Q sa C] with s hs room
  filter_upwards [hs] with n hn
  have : NeZero n := ⟨hn.1.ne'⟩
  refine ⟨hn.1,fun x hx hi => ?_⟩
  have he := places_fit (Q:=Q) (x:=x-log 2) (by linarith)
  have fit := (le_sub_iff_add_le.mp he).trans hi
  have lb := log_nonneg (by norm_num : (1:ℝ) ≤ 2)
  have sh := he.trans ((sub_le_self x lb).trans (hi.trans room))
  obtain ⟨E,_,_,ι,_,V,a,y,adm,small,lo⟩ := hn.2 C hc _ _ sh fit (bits_fit Q (x-log 2))
  have p := mul_lt_mul_of_pos_left (lower_bits Q (x-log 2))
    (mul_pos (by norm_num : (0:ℝ)<2) Radix.slope_pos)
  refine ⟨E,inferInstance,inferInstance,ι,inferInstance,V,a,y,adm,fun j l =>
    (small j l).mono (add_le_add le_rfl (le_sub_iff_add_le.mp he)),reports lo (by unfold amount; linarith only [p]),?_⟩
  refine lt_of_lt_of_le (lt_of_lt_of_le (by unfold amount; linarith only [p,lb]) lo) ?_
  unfold jointGain gain
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine sub_le_sub (sub_le_sub (J.center_mono ?_) le_rfl) le_rfl
  intro u l l' rel
  exact ⟨rel.1,fun hu => funext fun j => congrArg _ (congrFun (rel.2 hu) j)⟩

#print axioms reports
#print axioms double_range
end OrbArithmetic.Sectors
