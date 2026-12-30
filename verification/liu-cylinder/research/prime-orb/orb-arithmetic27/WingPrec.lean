import WingSecant
import OrbPrecision

/-! ## A profile serving every pulse at the same scale

Uses the Prime Orb arithmetic library and OpenAI math revision
0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.
-/
noncomputable section
namespace OrbArithmetic.Half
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

/-- One read per scale. Parameters of a particular pulse are quantified after the profile. -/
structure Window {q : ℕ} (s : Scale q sa) (F : Plane → ℝ) : Prop where
  le (P : Plane) : F P ≤ max (P 0) 0
  serves (p : Params q) : p.B ≤ (s.m : ℝ)^100 → Spread.OnWindow p F

def Sat {E : Type} [Finite E] (Q : DigitPrime K) (J : ColdPrice (ZMod Q.q)) (C : ℕ)
    (τ : ℝ) (F : Profile) (V : View Plane E) {n : ℕ} (o : Fin n → E → 𝓞 K) : Prop :=
  n * (τ * (1/2) * log Q.q - C * τ^2) ≤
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
      (i : Fin n) (P : Plane) (hs : P 0 = 1) :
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

#print axioms Sat.pull
#print axioms Flex.mono
end OrbArithmetic.Half
