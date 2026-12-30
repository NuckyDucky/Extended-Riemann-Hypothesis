import WidthRow
import ArcUniform

/-! ## A fixed ceiling on sustained prime excess -/
noncomputable section
namespace OrbArithmetic.Width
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
attribute [local instance] Mask.law LocalData.envelope Sensors.law Gain.law readKnowledge
variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
  {Q : DigitPrime K} {sa : ScaleParams} {q : ℕ}

theorem distance_index (K : Type) [Field K] [NumberField K] [IsGalois ℚ K]
    {c : ℝ} (hc : 0 < c) :
    ∃ D : ℕ, 2 ≤ D ∧ Supports c (Module.finrank ℚ K) (primeWeight (1 : Gal(K/ℚ))) D :=
  supports hc Module.finrank_pos (identity_density K) (primeWeight_nonneg _)

def surcharge (K : Type) [Field K] [NumberField K] [IsGalois ℚ K] {c : ℝ} (hc : 0 < c) :=
  toll c (Module.finrank ℚ K) (distance_index K hc).choose

def ceiling (d : ℕ) (E : ℝ) := (d:ℝ)*E + 1

lemma vanish {d : ℕ} (hd : 0 < d) {E L : ℝ} (hL : ceiling d E ≤ L) :
    deficit d E (L-1) = 0 := by
  rw [deficit, max_eq_right (sub_nonpos.mpr ((le_div_iff₀ (by exact_mod_cast hd : (0:ℝ)<d)).mpr
    (by unfold ceiling at hL; linarith only [hL])))]

def RunBound (K : Type) [Field K] [NumberField K] [IsGalois ℚ K] (s : Scale q sa) (E : ℝ) : Prop :=
  ∀ {c : ℝ} (hc : 0 < c) {N : ℕ} (R : Row c N) (g : Gal(K/ℚ)),
    R.Runs (HighPoint s (Module.finrank ℚ K) (primeWeight g) (E + surcharge K hc)) →
    (∑ i, R.width i) < ceiling (Module.finrank ℚ K) E

theorem reject {s : Scale Q.q sa} {C : ℕ} (ok : Ready Q (C+0) s)
    {E : ℝ} (he : 0 ≤ E)
    {A : Type} [Field A] [IsAlgClosed A] {H : ColdPrice A} {i : K →+* A}
    {J : ColdPrice (ZMod Q.q)} (hPF : H.ProductFormulaAt i)
    (hred : IsReduction (H.global i) Q.res J)
    {L ι : Type} [Finite L] [Nonempty L] [Fintype ι] {n : ℕ} [NeZero n]
    {V : View Plane L} {lows : ι → Low Q L} {y : Fin n → L → 𝓞 K}
    (adm : Admissible Q s C V lows y)
    (narrow : ∀ j l, WidthLE (y j l) (s.m * Q.c + E))
    {β : Type} (f : L → β) (hf : ∀ l l', (∀ j, y j l = y j l') → f l = f l')
    (expensive : 4 + cost (Module.finrank ℚ K) 0 ≤ jointGain (H.restrict i) J V lows n f) :
    RunBound K s E := by
  intro c hc N R g runs
  by_contra! hL
  obtain ⟨hD,sup⟩ := (distance_index K hc).choose_spec
  have start : Start (Q := Q) s g⁻¹ E
      (deficit (Module.finrank ℚ K) E ((∑ i, R.width i)-1))
      (1/(s.b:ℝ)^39 + exp (-0)) := from_row (Q := Q) (s := s) (E := E) (g := g⁻¹) R hD sup (le_refl 0)
    (by rw [inv_inv,add_zero]; exact runs)
  rw [vanish Module.finrank_pos hL] at start
  have b := Width.joint (C := C) (j := 0) ok g⁻¹ he start hPF adm narrow hred f hf
  rw [pow_zero,div_one,neg_zero,exp_zero] at b
  have hb : 1 ≤ (s.b:ℝ)^39 := one_le_pow₀ (by exact_mod_cast s.b_pos)
  linarith only [b,expensive,one_div_le_one_div_of_le (by norm_num : (0:ℝ)<1) hb]

/-- A single width, chosen before the scale, minimum interval length or direction. -/
theorem bounded_runs (Q : DigitPrime K) (hq : 1000000 ≤ Q.q) :
    ∃ E : ℝ, 0 < E ∧ ∀ᶠ z in Varying.horizon Q.q, RunBound K z.2 E := by
  obtain ⟨H,i,J,hPF,hred⟩ := price_pair Q
  obtain ⟨I,lower⟩ := Varying.fixed_expensive Q hq (H.restrict i) J
  obtain ⟨M,hM,b,_,large⟩ := lower (4 + cost (Module.finrank ℚ K) 0)
  refine ⟨Thin.overhead Q (81*b),Thin.overhead_pos _ _,?_⟩
  filter_upwards [large,Varying.ready Q (I+3+0)] with z hs ok
  obtain ⟨L,_,_,ι,_,n,_,V,a,y,adm,narrow,_,expensive⟩ := hs
  let p := Thin.fixed (81*b) M hM
  let e := Signed.pack 3 p.bits
  intro c hc N R g
  exact reject (C := I+3) ok (Thin.overhead_pos _ _).le hPF hred adm narrow
    (Signed.report e ∘ Thin.words p Q z.2.m y)
    (fun _ _ h => congrArg (Signed.report e)
      (funext fun j => congrArg (Thin.word p Q z.2.m) (h j))) (expensive e) hc R g

#print axioms distance_index
#print axioms vanish
#print axioms reject
#print axioms bounded_runs
end OrbArithmetic.Width
