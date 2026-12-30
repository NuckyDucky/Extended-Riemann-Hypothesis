import WidthDemand

/-! ## Single-position excess permits arbitrarily expensive receivers

Adapts the Prime Orb word and carry proofs and OpenAI math DigitSum
(revision 0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0).
-/
noncomputable section
namespace OrbArithmetic.Spectrum
open OrbArithmetic.Thin OrbArithmetic.Radix
open scoped Classical
open FieldTarget Filter NumberField Real
open OAI.NumberTheory.ExtendedRiemannHypothesis
open Primes DigitSum Resonance Birth
open OAI.NumberTheory.Transcendence.Tensor (Plane)
set_option maxHeartbeats 900000
set_option maxRecDepth 5000
set_option linter.concreteInstances false
open FieldTarget.WordTrial (rate rate_lower)
open FieldTarget.AxisLedger (carryOverhead Extended liftPart)

open OrbArithmetic.Cylinders OrbArithmetic.Points OrbArithmetic.Sampling
open Signed Activation Activation.Extraction
attribute [local instance] Mask.law LocalData.envelope Sensors.law Gain.law readKnowledge
variable {K : Type} [Field K] [NumberField K] {sa : ScaleParams}
  {Q : DigitPrime K} {s : Scale Q.q sa}
  {A : Type} [Field A] {H : ColdPrice A} {i : K →+* A} {J : ColdPrice (ZMod Q.q)}
  {E ι X : Type} [Finite E] [Nonempty E] [Fintype ι]
  {n slots bits C j : ℕ} [NeZero n] {x loss : ℝ}
  {V : View Plane E} {a : ι → Low Q E} {y : Fin n → E → 𝓞 K}

variable [IsGalois ℚ K] [IsAlgClosed A]

omit [IsGalois ℚ K] in
lemma first_growth (Q : DigitPrime K) (sa : ScaleParams) (loss : ℝ) :
    Tendsto (fun s : Scale Q.q sa =>
        Radix.slope * (74/81) * amount Q (√(log s.m)) - loss)
      (Scale.large Q.q sa) atTop := by
  have t : Tendsto (fun s : Scale Q.q sa => √(log s.m)) (Scale.large Q.q sa) atTop :=
    tendsto_sqrt_atTop.comp (tendsto_log_atTop.comp Scale.tendsto_m_real)
  have d : 0 < (Module.finrank ℚ K:ℝ) := by
    exact_mod_cast (show 0 < Module.finrank ℚ K from Module.finrank_pos)
  have p : 0 < Radix.slope * (74/81) := mul_pos Radix.slope_pos (by norm_num)
  have shift {f : Scale Q.q sa → ℝ} (hf : Tendsto f (Scale.large Q.q sa) atTop) (c : ℝ) :
      Tendsto (fun s => f s - c) (Scale.large Q.q sa) atTop := by
    refine tendsto_atTop.2 fun a => ?_
    filter_upwards [hf.eventually (eventually_ge_atTop (a+c))] with s hs
    exact le_sub_iff_add_le.mpr hs
  exact shift ((shift (shift ((shift t Q.C).const_mul_atTop d) (log Q.q)) (log 2)).const_mul_atTop p) loss

/-- Fix a compatible price pair and the dilation exponent before asking for
arbitrarily large excess L and price T. The first 277 report alone exceeds T.
Every receiver, including a receiver chosen after the phase, pays more than T
with its own readout error included. -/
theorem separation (Q : DigitPrime K) (hq : 1000000 ≤ Q.q)
    {J : ColdPrice (ZMod Q.q)} (hPF : H.ProductFormulaAt i)
    (hred : IsReduction (H.global i) Q.res J)
    {N : ℕ} (hn : 100000 ≤ N) :
    ∃ (C : ℕ) (loss : ℝ), ∀ L T : ℝ,
    ∃ᶠ s in Scale.large Q.q (params Q.q N (Sharp.h_one Q hq) hn),
      Peak.High K s L ∧ Demand Q s H i J C (√(log s.m)) loss T := by
  let sa := params Q.q N (Sharp.h_one Q hq) hn
  obtain ⟨C₀,err,e⟩ := Spectrum.range Q hq sa hPF hred
  let C := C₀+1
  refine ⟨C,err,fun L T => ?_⟩
  have t : Tendsto (fun s : Scale Q.q sa => √(log s.m)) (Scale.large Q.q sa) atTop :=
    tendsto_sqrt_atTop.comp (tendsto_log_atTop.comp Scale.tendsto_m_real)
  have enough := (first_growth Q sa err).eventually (eventually_ge_atTop T)
  have h := Peak.peaks K Q.prime_q (Sharp.h_one Q hq) hn L
  refine (h.and_eventually ((e C (Nat.le_succ _) 1).and ((Points.ready Q sa (C+1)).and
    (enough.and (t.eventually (eventually_ge_atTop Q.C)))))).mono ?_
  rintro s ⟨high,⟨n,_,r⟩,ok,raw,lower⟩
  have le : √(log s.m) ≤ (C:ℝ)*√(log s.m) :=
    le_mul_of_one_le_left (sqrt_nonneg _) (by exact_mod_cast Nat.succ_pos C₀)
  obtain ⟨E,_,_,ι,_,V,a,y,f,narrow,val⟩ := r _ lower le
  exact ⟨high,demand hPF hred ok raw (sqrt_nonneg _) f narrow val⟩

theorem point_counterexample (Q : DigitPrime K) (hq : 1000000 ≤ Q.q)
    {N : ℕ} (hn : 100000 ≤ N) :
    ∃ (H : ColdPrice (AlgebraicClosure ℚ)) (i : K →+* AlgebraicClosure ℚ)
      (J : ColdPrice (ZMod Q.q)), H.ProductFormulaAt i ∧ IsReduction (H.global i) Q.res J ∧
      ∃ (C : ℕ) (loss : ℝ), ∀ L T : ℝ,
      ∃ᶠ s in Scale.large Q.q (params Q.q N (Sharp.h_one Q hq) hn),
        Peak.High K s L ∧ Demand Q s H i J C (√(log s.m)) loss T := by
  obtain ⟨H,i,J,hpf,hr⟩ := price_pair Q
  exact ⟨H,i,J,hpf,hr,separation Q hq hpf hr hn⟩

#print axioms first_growth
#print axioms separation
#print axioms point_counterexample
end OrbArithmetic.Spectrum
