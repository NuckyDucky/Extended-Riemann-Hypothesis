import SpanRange
import SpanLine

/-! ## The full receiver price and simultaneous high report bounds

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
open OrbArithmetic.Half (tilt)
open OrbArithmetic.Spectrum (places places_fit)
attribute [local instance] Mask.law LocalData.envelope Sensors.law Gain.law readKnowledge

variable {A : Type} [Field A] {H : ColdPrice A} {i : K →+* A}
  {R x : ℝ} {I : ℕ}

/-- An upper bound for every admissible view, uniform in the direction and requested precision.
This uses the height allowance x itself. -/
def Cover (Q : DigitPrime K) (s : Scale Q.q sa) (H : ColdPrice A) (i : K →+* A)
    (C : ℕ) (x B : ℝ) : Prop :=
  ∀ {E ι : Type} [Finite E] [Nonempty E] [Fintype ι] {n : ℕ} [NeZero n]
    {V : View Plane E} {a : ι → Low Q E} {y : Fin n → E → 𝓞 K},
    Allowed Q s C x V a y → ∀ (g : Gal(K/ℚ)) (t : ℝ),
      Nonempty (Receiver Q H i V a y g (s.m*Q.c+x) t B)

theorem Cover.bound (h : Cover Q s H i C x l) (red : IsReduction (H.global i) Q.res J)
    [Finite E] [Nonempty E] [Fintype ι] [NeZero n] (adm : Allowed Q s C x V a y) :
    gain (H.restrict i) J V a y ≤ l := by
  have lim : Tendsto (fun t : ℝ => l + (1/50)*exp (-t)) atTop (𝓝 l) := by
    simpa using (tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).const_mul (1/50:ℝ)
      |>.const_add l
  apply le_of_tendsto_of_tendsto tendsto_const_nhds lim
  exact Eventually.of_forall fun t => (h adm 1 t).some.query red y (fun _ _ _ e => e)

/-- On a single arithmetic sample, every high report meets its image bound and
any one receiver, even with a different direction and precision, pays for the whole tuple. -/
def Witness (Q : DigitPrime K) (s : Scale Q.q sa) (H : ColdPrice A) (i : K →+* A)
    (J : ColdPrice (ZMod Q.q)) (C n : ℕ) (x L : ℝ) : Prop :=
  ∃ (E : Type) (_ : Finite E) (_ : Nonempty E) (ι : Type) (_ : Fintype ι)
    (V : View Plane E) (a : ι → Low Q E) (y : Fin n → E → 𝓞 K),
    Allowed Q s C x V a y ∧
    (∃ D : ℕ, Universal Q s (H.restrict i) J D (places Q x) L V a y) ∧
    tilt K x - (rounding Q+L) < gain (H.restrict i) J V a y ∧
    ∀ (g : Gal(K/ℚ)) (h t B : ℝ), Receiver Q H i V a y g h t B →
      gain (H.restrict i) J V a y ≤ B + (1/50)*exp (-t)

theorem Room.witness [NeZero n] (h : Room Q s (H.restrict i) J I n l R)
    (red : IsReduction (H.global i) Q.res J)
    (hc : I ≤ C) (hx : Q.C ≤ x) (hr : x ≤ R) : Witness Q s H i J C n x l := by
  obtain ⟨E,_,_,ι,_,V,a,y,adm,D,u⟩ := h C hc _ ((places_fit (Q:=Q) hx).trans hr)
  refine ⟨E,inferInstance,inferInstance,ι,inferInstance,V,a,y,adm.mono (places_fit hx),⟨D,u⟩,
    floor_price u hx,?_⟩
  exact fun _ _ _ _ w => w.query red y (fun _ _ _ e => e)

variable [IsGalois ℚ K] [IsAlgClosed A]
open OrbArithmetic.Points

theorem upper (K : Type) [Field K] [NumberField K] [IsGalois ℚ K] :
    ∃ F : ℝ, 0 < F ∧ ∀ (Q : DigitPrime K) (C : ℕ),
      ∀ᶠ z in Varying.horizon Q.q, ∀ {A : Type} [Field A] [IsAlgClosed A]
      {H : ColdPrice A} {i : K →+* A}, H.ProductFormulaAt i →
      ∀ x : ℝ, 0 ≤ x → Cover Q z.2 H i C x (tilt K x + F) := by
  obtain ⟨w,st⟩ := Width.stock Module.finrank_pos (identity_density K)
  refine ⟨Width.overhead (Module.finrank ℚ K) w+1,by unfold Width.overhead; positivity,?_⟩
  intro Q C
  filter_upwards [Varying.ready Q (C+0)] with z ok A _ _ H i pf x hx E ι _ _ _ n _ V a y adm g t
  have he : 0 ≤ z.2.m * Q.c + x := by have := Q.c_pos; positivity
  have h := linear (C:=C) (j:=0) (Width.start_empty Q z.2 g hx) st ok he H i pf adm t
  unfold Width.linearBill at h
  unfold tilt
  rwa [pow_zero,div_one,add_zero,add_comm 1,add_assoc] at h

#print axioms Cover.bound
#print axioms Room.witness
#print axioms upper
end OrbArithmetic.Span
