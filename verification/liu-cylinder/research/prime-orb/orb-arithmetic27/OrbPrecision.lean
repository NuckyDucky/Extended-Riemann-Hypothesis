import OrbPlan
import OrbFoundation

/-!
## Separate the price precision from the clock size

Adapted from the OpenAI math comparison and seed interfaces, revision
0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.
The test pays an error of order τ². The clock only needs 1/R ≤ τ².
-/
noncomputable section
namespace OrbArithmetic.Thin
open FieldTarget Filter NumberField Real
open OAI.NumberTheory.ExtendedRiemannHypothesis
open Primes DigitSum Resonance Birth
open OAI.NumberTheory.Transcendence.Tensor (Plane)
set_option maxHeartbeats 900000
set_option maxRecDepth 5000
set_option linter.concreteInstances false
variable {K : Type} [Field K] [NumberField K] {sa : ScaleParams}
variable {Q : DigitPrime K} {s : Scale Q.q sa} {H : ColdPrice K} {J : ColdPrice (ZMod Q.q)}

open private credit_step from OAI.NumberTheory.ExtendedRiemannHypothesis.DigitSum.Estimates

structure Prec {q : ℕ} {u : Scale q sa} (d : Digit u) where
  τ : ℝ
  pos : 0 < τ
  one : τ ≤ 1
  fine : d.R⁻¹ ≤ τ^2
  credit_le : credit u.N d.j + τ ≤ credit u.N (d.j+1)

variable {q : ℕ} {u : Scale q sa}
def ordinary (d : Digit u) : Prec d :=
  ⟨d.τ,d.τ_pos,d.τ_le_one,d.τ_sq.ge,credit_step_τ d⟩

def gap (d : Digit u) : ℝ := (u.N:ℝ) - d.j

lemma gap_one (d : Digit u) : 1 ≤ gap d := by
  rw [gap, le_sub_iff_add_le,add_comm]
  exact_mod_cast d.lt

lemma fine_high {d : Digit u} (hd : ¬ d.low) {A : ℝ} (ha : 1 ≤ A) (hm : A ≤ log u.m) :
    (gap d + A)^4 ≤ d.R := by
  have h1 := gap_one d
  rw [Digit.R,d.r_high hd]
  change _ ≤ (gap d + log u.m)^20
  exact (pow_le_pow_left₀ (by linarith) (add_le_add le_rfl hm) 4).trans
    (pow_le_pow_right₀ (by linarith) (by decide))

def focused {d : Digit u} (hd : ¬ d.low) {A : ℝ} (ha : 1 ≤ A) (hm : A ≤ log u.m) :
    Prec d where
  τ := ((gap d + A)^2)⁻¹
  pos := by have := gap_one d; exact inv_pos.mpr (pow_pos (by linarith) _)
  one := inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith [gap_one d]))
  fine := by
    rw [inv_pow,← pow_mul]
    apply inv_anti₀ _ (fine_high hd ha hm)
    exact pow_pos (by linarith [gap_one d]) _
  credit_le := by
    refine le_trans (add_le_add le_rfl ?_) (credit_step d.lt)
    rw [one_div]
    change _ ≤ (gap d ^ 2)⁻¹
    have h1 : 0 < gap d := by linarith [gap_one d]
    apply inv_anti₀ (by positivity)
    gcongr
    linarith

def Sat {E : Type} [Finite E] (Q : DigitPrime K) (J : ColdPrice (ZMod Q.q)) (C : ℕ)
    (τ : ℝ) (F : Profile) (V : View Plane E) {n : ℕ} (o : Fin n → E → 𝓞 K) : Prop :=
  n * (τ * apertureMass * log Q.q - C * τ^2) ≤
    J.readCost V (fun e i => Q.res (o i e)) (F.scale τ)

lemma Sat.pull [FiniteRead] {C C' n : ℕ} {τ : ℝ} {F : Profile}
    {S T : State} {f : Hom S T} {ε : ℝ} {o : Fin n → S.E → 𝓞 K}
    (hf : Born f ε) (h : Sat Q J C τ F S.view o)
    (he : ε + n * (C * τ^2) ≤ n * (C' * τ^2)) :
    Sat Q J C' τ F T.view (fun i ↦ o i ∘ f) := by
  let x (e : S.E) (i : Fin n) := Q.res (o i e)
  change _ ≤ J.readCost S.view x _ at h
  change _ ≤ J.readCost T.view (x ∘ f) _
  linarith only [h, he, (abs_le.mp (hf.read J x (F.scale τ))).1]

structure Flex (Q : DigitPrime K) (H : ColdPrice K) (J : ColdPrice (ZMod Q.q))
    (C : ℕ) {s : Scale Q.q sa} (d : Digit s) (pr : Prec d) (w : ℝ) (F : Profile)
    {E : Type} [Finite E] (V : View Plane E)
    {ι : Type} [Fintype ι] (lows : ι → Low Q E) {n : ℕ} (o z : Fin n → E → 𝓞 K) : Prop where
  low : LowOK V n lows ((s.m : ℝ) * (s.b : ℝ) ^ 10) ((s.m : ℝ) ^ C)
  height (i : Fin n) (e : E) :
    WidthLE (z i e) w
  tag {k : Type} [Field k] {A : SpectralAlgebra k s.m}
      (t : TagTest Q s A E) (good : t.Good V lows)
      (i : Fin n) (P : Plane) (hP : P ∈ aperturePlus) (hs : P 0 = 1) :
    A.Pass s.m (t.eval (z i)) (Momentum.of P)
  birth :
    H.center V + charge lows ≤ J.center (V.withLows lows) + n * (C * pr.τ^2)
  peel (i : Fin n) :
    (V.withLows lows).Knows Q.q (fun e => Q.red s.N (z i e - Q.β d.j * o i e)) F
  standalone : Sat Q J C pr.τ F (V.withLows lows) o

variable {C C' : ℕ} {d : Digit s} {F : Profile} {E : Type} [Finite E]
    {V : View Plane E} {ι : Type} [Fintype ι] {lows : ι → Low Q E}
    {n : ℕ} {o z : Fin n → E → 𝓞 K} {pr : Prec d} {w : ℝ}

lemma Flex.mono (h : Flex Q H J C d pr w F V lows o z) (hC : C ≤ C') :
    Flex Q H J C' d pr w F V lows o z where
  low := h.low.mono le_rfl (pow_le_pow_right₀ (by exact_mod_cast s.m_pos) hC)
  height := h.height
  tag := h.tag
  birth := h.birth.trans (by gcongr)
  peel := h.peel
  standalone := by
    unfold Sat
    refine le_trans ?_ h.standalone
    gcongr

lemma ordinary_digit (hd : d.low) (h : FullDigit Q H J C d F V lows o z) :
    Flex Q H J C d (ordinary d) (d.j * Q.c + s.m * log d.R ^ C) F V lows o z where
  low := h.low
  height i e := by simpa only [ite_eq_left hd] using h.height i e
  tag := h.tag
  birth := by simpa only [ordinary,d.τ_sq,div_eq_mul_inv] using h.birth
  peel := h.peel
  standalone := by simpa only [Sat,Saturation,ordinary,d.τ_sq,div_eq_mul_inv] using h.standalone

#print axioms focused
#print axioms Sat.pull
#print axioms Flex.mono
#print axioms ordinary_digit
end OrbArithmetic.Thin
