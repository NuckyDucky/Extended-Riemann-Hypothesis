import TowerCollect
import ChannelWord

/-! ## Budgets for an arbitrary terminal digit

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

def quota (Q : DigitPrime K) (D j : ℕ) (c : ℝ) : ℝ :=
  (j:ℝ)*log Q.q*(1/2) - c * penalty Q D - log Q.q

def standard (s : Scale Q.q sa) := (s.m:ℝ) * (s.b:ℝ)^10

def delta (s : Scale Q.q sa) (i : ℕ) := credit s.N (i+1) - credit s.N i

open private Half.payment Half.schedule from WingFlex

lemma schedule (d : Digit s) (pr : Prec d) (D j : ℕ) (c : ℝ) :
    quota Q D (j+1) (c+delta s d.j) + D * pr.τ ^ 2 ≤
      quota Q D j c + Half.payment Q D pr := by
  have h := Half.schedule (fixed 0 0 le_rfl) (⟨∅,fun _ => ∅⟩ : ReadFrame) Q D d pr
  unfold Half.wordQuota at h
  unfold quota delta
  push_cast at h ⊢
  linear_combination h

variable (baseWidth : ℝ) (slots : ℕ)
structure Progress (s : Scale Q.q sa) (H : ColdPrice K) (J : ColdPrice (ZMod Q.q))
    (D : ℕ) (r : ReadFrame) (j : ℕ) (c mass : ℝ) (B : View Plane X) (u : X → Fin n → ZMod (Q.q^slots))
    {E : Type} [Finite E] (V : View Plane E) {ι : Type} [Fintype ι] (lows : ι → Low Q E)
    (y w : Fin n → E → 𝓞 K) (proj : E → X) : Prop where
  base : B.comap proj ≤ V
  high (i e) : Sectors.high Q s.m slots (y i e) = u (proj e) i
  low : LowOK V n lows
    mass
    ((j : ℝ) * (s.m : ℝ) ^ D)
  has (i) (u) (hu : u ∈ r.anchors) : V.Has u (y i)
  output (i e) : WidthLE (y i e) (limit slots Q s.m)
  width (i e) : WidthLE (w i e) (baseWidth + c)
  tag {k : Type} [Field k] {A : SpectralAlgebra k s.m}
      (t : TagTest Q s A E) (good : t.Good V lows)
      (i : Fin n) (P : Plane) (hs : P 0 = 1) :
    A.Pass s.m (t.eval (w i - y i)) (Momentum.of P)
  onto : Function.Surjective proj
  price (U : View Plane X) :
    J.center (B ⊔ U) - H.center B + n * quota Q D j c ≤
      J.center (V.withLows lows ⊔ U.comap proj) - H.center V - charge lows +
      J.readCost (V.withLows lows ⊔ U.comap proj) (residue Q j w) r.F

def Reach (Q : DigitPrime K) (s : Scale Q.q sa) (H : ColdPrice K) (J : ColdPrice (ZMod Q.q))
    (D : ℕ) (r : ReadFrame) (n j : ℕ) (c mass : ℝ) (B : View Plane X) (u : X → Fin n → ZMod (Q.q^slots)) : Prop :=
  ∃ (E : Type) (_ : Finite E) (_ : Nonempty E) (ι : Type) (_ : Fintype ι)
    (V : View Plane E) (lows : ι → Low Q E)
    (y w : Fin n → E → 𝓞 K) (proj : E → X), Progress baseWidth slots s H J D r j c mass B u V lows y w proj


attribute [local instance] readKnowledge
theorem start [FiniteRead] (hr : Frame s r) (hw : s.N*Q.c ≤ baseWidth)
    (fit : limit slots Q s.m ≤ baseWidth)
    (B : View Plane X) (u : X → Fin n → ZMod (Q.q^slots)) (held : ∀ t ∈ r.anchors, B.Has t u) :
    Reach baseWidth slots Q s H J D r n s.m (credit s.N s.m) (s.m * standard s) B u := by
  let p := fixed 0 (baseWidth-s.N*Q.c) (sub_nonneg.mpr hw)
  have e : widthAt p Q s s.m = baseWidth + credit s.N s.m := by
    change s.N*Q.c + (baseWidth-s.N*Q.c) + _ = _
    ring
  have hi := fit.trans (le_add_of_nonneg_right (credit_nonneg s.m_le_N))
  obtain ⟨E,_,_,ι,_,V,a,y,w,f,h⟩ := Channel.start (D:=D) (H:=H) (J:=J)
    p slots rfl (hi.trans_eq e.symm) hr B u held
  refine ⟨E,inferInstance,inferInstance,ι,inferInstance,V,a,y,w,f,h.base,h.high,h.low,h.has,
    h.output,fun i z => (h.width i z).mono e.le,h.tag,h.onto,?_⟩
  intro U
  simpa only [Half.wordQuota,show p.bits = 0 from rfl,Nat.cast_zero,mul_zero,zero_mul,
    add_zero,quota] using h.price U

#print axioms schedule
#print axioms start
end OrbArithmetic.Tower
