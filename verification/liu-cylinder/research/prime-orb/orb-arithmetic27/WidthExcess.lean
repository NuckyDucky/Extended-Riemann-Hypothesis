import WidthLimit
import ArcUniform

/-! ## A uniform negative exponential moment of prime surpluses -/
noncomputable section
namespace OrbArithmetic.Width.Intervals
open Filter Real Topology NumberField FieldTarget
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.ExtendedRiemannHypothesis
open Primes Activation Activation.High
set_option linter.concreteInstances false
set_option maxRecDepth 5000
set_option maxHeartbeats 950000
open OrbArithmetic.Windows
open scoped Classical
open OrbArithmetic.Points OrbArithmetic.Layers
open Activation.Extraction Activation.LowSensors
open OAI.NumberTheory.Transcendence.Tensor



variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
  {Q : DigitPrime K} {sa : ScaleParams} {q : ℕ} {E : ℝ}
attribute [local instance] Mask.law LocalData.envelope Sensors.law Gain.law readKnowledge

/-- The same E works at every later scale, every direction, and every finite family
of disjoint intervals, without a prescribed minimum width or common surplus. -/
def Bound (K : Type) [Field K] [NumberField K] (s : Scale q sa) (E : ℝ) : Prop :=
  ∀ {I : Type} [Fintype I] (R : Family I) (g : Gal(K/ℚ)) (r : I → ℝ),
    (Module.finrank ℚ K:ℝ)*E ≤ ∑ i, R.w i →
    R.Hot s (Module.finrank ℚ K) g E r → 1 < Family.Trim.total R r

theorem reject {s : Scale Q.q sa} {C : ℕ} (ok : Ready Q (C+0) s) (he : 0 ≤ E)
    {A : Type} [Field A] [IsAlgClosed A] {H : ColdPrice A} {i : K →+* A}
    {J : ColdPrice (ZMod Q.q)} (hPF : H.ProductFormulaAt i)
    (hred : IsReduction (H.global i) Q.res J)
    {L ι : Type} [Finite L] [Nonempty L] [Fintype ι] {n : ℕ} [NeZero n]
    {V : View Plane L} {lows : ι → Low Q L} {y : Fin n → L → 𝓞 K}
    (adm : Admissible Q s C V lows y)
    (narrow : ∀ j l, WidthLE (y j l) (s.m * Q.c + E))
    {β : Type} (f : L → β) (hf : ∀ l l', (∀ j, y j l = y j l') → f l = f l')
    (expensive : 4 + Width.cost (Module.finrank ℚ K) 0 ≤
      jointGain (H.restrict i) J V lows n f) :
    Bound K s E := by
  intro I _ R g r len hot
  by_contra! pay
  have hd : (0:ℝ) < Module.finrank ℚ K := by exact_mod_cast Module.finrank_pos
  have gone : deficit (Module.finrank ℚ K) E (∑ i, R.w i) = 0 := by
    rw [deficit,max_eq_right]
    exact sub_nonpos.mpr ((le_div_iff₀ hd).mpr (by rw [mul_comm];exact len))
  have b := Family.joint (C := C) (j := 0) (g := g⁻¹) (R := R) (r := r) ok he
    (by rwa [inv_inv]) (Family.reserve pay) hPF adm narrow hred f hf
  rw [gone,pow_zero,div_one] at b
  have hb : 1 ≤ (s.b:ℝ)^39 := one_le_pow₀ (by exact_mod_cast s.b_pos)
  linarith only [b,expensive,pay,one_div_le_one_div_of_le (by norm_num : (0:ℝ)<1) hb]

theorem excess_sum (Q : DigitPrime K) (hq : 1000000 ≤ Q.q) :
    ∃ E : ℝ, 0 < E ∧ ∀ᶠ z in Varying.horizon Q.q, Bound K z.2 E := by
  obtain ⟨H,i,J,hPF,hred⟩ := price_pair Q
  obtain ⟨I,lower⟩ := Varying.fixed_expensive Q hq (H.restrict i) J
  obtain ⟨M,hM,b,_,large⟩ := lower (4 + Width.cost (Module.finrank ℚ K) 0)
  refine ⟨Thin.overhead Q (81*b),Thin.overhead_pos _ _,?_⟩
  filter_upwards [large,Varying.ready Q (I+3+0)] with z hs ok
  obtain ⟨L,_,_,ι,_,n,_,V,a,y,adm,narrow,_,expensive⟩ := hs
  let p := Thin.fixed (81*b) M hM
  let e := Signed.pack 3 p.bits
  intro Z _ R g r
  exact reject (C := I+3) ok (Thin.overhead_pos _ _).le hPF hred adm narrow
    (Signed.report e ∘ Thin.words p Q z.2.m y)
    (fun _ _ h => congrArg (Signed.report e)
      (funext fun j => congrArg (Thin.word p Q z.2.m) (h j))) (expensive e) R g r

theorem uniform (Q : DigitPrime K) (hq : 1000000 ≤ Q.q) :
    ∃ (B D : ℕ) (E : ℝ), 0 < E ∧
      ∀ {P : ScaleParams} (s : Scale Q.q P), B ≤ s.b → (log s.m)^D ≤ s.b →
        Bound K s E := by
  obtain ⟨E,he,h⟩ := excess_sum Q hq
  obtain ⟨B,D,hb⟩ := Varying.cutoff h
  exact ⟨B,D,E,he,hb⟩

#print axioms reject
#print axioms excess_sum
#print axioms uniform
end OrbArithmetic.Width.Intervals
