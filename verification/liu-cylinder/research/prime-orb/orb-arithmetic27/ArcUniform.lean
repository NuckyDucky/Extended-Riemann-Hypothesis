import ArcWord

/-! ## Constants independent of the scale parameters and band -/
noncomputable section
namespace OrbArithmetic.Varying
open FieldTarget Filter NumberField Real
open OAI.NumberTheory.ExtendedRiemannHypothesis
open Primes DigitSum Resonance Birth
open OAI.NumberTheory.Transcendence.Tensor (Plane)
open OrbArithmetic.Thin
set_option maxHeartbeats 950000
set_option maxRecDepth 5000
set_option linter.concreteInstances false
variable {K : Type} [Field K] [NumberField K] {sa : ScaleParams} {q : ℕ}
variable {Q : DigitPrime K} {s : Scale Q.q sa} {H : ColdPrice K} {J : ColdPrice (ZMod Q.q)}
open MeasureTheory Points Windows
open OAI.NumberTheory.Transcendence.Tensor
open Activation Activation.High Activation.Extraction
attribute [local instance] Mask.law LocalData.envelope Sensors.law Gain.law readKnowledge

theorem fixed_test (Q : DigitPrime K) (hq : 1000000 ≤ Q.q) :
    ∃ (C : ℕ) (E : ℝ), 0 < E ∧ ∀ᶠ z in horizon Q.q, TestAt Q z.2 C E := by
  obtain ⟨H,i,J,hPF,hred⟩ := price_pair Q
  obtain ⟨I,lower⟩ := fixed_expensive Q hq (H.restrict i) J
  obtain ⟨M,hM,b,_,large⟩ := lower 10
  refine ⟨I+3,Thin.overhead Q (81*b),Thin.overhead_pos _ _,?_⟩
  filter_upwards [large] with z hs
  let s := z.2
  obtain ⟨L,_,_,ι,_,n,_,V,a,y,adm,narrow,_,expensive⟩ := hs
  let p := Thin.fixed (81*b) M hM
  let e := Signed.pack 3 p.bits
  exact ⟨_,inferInstance,inferInstance,H,i,J,hPF,hred,L,inferInstance,inferInstance,
    ι,inferInstance,n,inferInstance,V,a,y,adm,narrow,_,
    Signed.report e ∘ Thin.words p Q s.m y,
    fun _ _ h => congrArg (Signed.report e)
      (funext fun j => congrArg (Thin.word p Q s.m) (h j)),expensive e⟩


variable [IsGalois ℚ K]

theorem simultaneous (Q : DigitPrime K) (hq : 1000000 ≤ Q.q) :
    ∃ A B : ℝ, 0 < A ∧ 0 < B ∧ ∀ᶠ z in horizon Q.q,
      volume (exceptions K z.2 (A*log z.2.m)) ≤ ENNReal.ofReal B := by
  obtain ⟨C,E,he,late⟩ := fixed_test Q hq
  obtain ⟨ha,hb⟩ := const_pos (C := C) (d := Module.finrank ℚ K) Module.finrank_pos he.le
  refine ⟨_,_,ha,hb,?_⟩
  filter_upwards [late,Varying.ready Q (C+0)] with z hs ok
  exact hs.all hq ok he.le

def FullControl (K : Type) [Field K] [NumberField K] (q D B : ℕ) (A W : ℝ) : Prop :=
  ∀ {sa : ScaleParams} (s : Scale q sa), B ≤ s.b → (log s.m)^D ≤ s.b →
    volume (fullSet K s (A*log s.m)) ≤ ENNReal.ofReal W

theorem uniform (Q : DigitPrime K) (hq : 1000000 ≤ Q.q) :
    ∃ (D B : ℕ) (A W : ℝ), 0 < D ∧ 0 < A ∧ 0 < W ∧ FullControl K Q.q D B A W := by
  obtain ⟨A,W,ha,hw,late⟩ := simultaneous Q hq
  have h : ∀ᶠ z in horizon Q.q, volume (fullSet K z.2 ((A+2)*log z.2.m)) ≤
      ENNReal.ofReal (W+2*Module.finrank ℚ K) := by
    filter_upwards [late,tl.eventually (eventually_ge_atTop 1)] with z hs hm
    apply transfer _ hw.le hs
    change 1 ≤ log z.2.m at hm
    linarith only [hm]
  obtain ⟨B,D,large⟩ := cutoff h
  refine ⟨D+1,max 3 B,A+2,W+2*Module.finrank ℚ K,by omega,by positivity,by positivity,?_⟩
  intro P s hb hd
  obtain ⟨h3,hb'⟩ := max_le_iff.mp hb
  have h3' : (3:ℝ) ≤ s.m := by exact_mod_cast (h3.trans s.b_le_m)
  have hl : 1 ≤ log s.m := (le_log_iff_exp_le (by linarith)).mpr (exp_one_lt_three.le.trans h3')
  exact large s hb' ((pow_le_pow_right₀ hl (Nat.le_succ _)).trans hd)

#print axioms simultaneous
#print axioms uniform
end OrbArithmetic.Varying
