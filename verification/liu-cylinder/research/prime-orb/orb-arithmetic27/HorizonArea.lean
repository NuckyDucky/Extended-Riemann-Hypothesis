import HorizonChosen
import RateAnalytic
import ArcUniform

/-! ## Uniform exceptional volume from a three-sign 277 observation

Uses the Prime Orb arithmetic library and OpenAI math revision
0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.
-/
noncomputable section
namespace OrbArithmetic.Horizon
open Filter Real NumberField FieldTarget
open OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis
open Primes Activation Activation.High Activation.Extraction Activation.LowSensors
open OrbArithmetic.Windows
open scoped Topology Classical
set_option linter.concreteInstances false
set_option maxRecDepth 6000
set_option maxHeartbeats 950000
open MeasureTheory
open OrbArithmetic.Points
variable {K : Type} [Field K] [NumberField K] {Q : DigitPrime K} {sa : ScaleParams}
attribute [local instance] Mask.law LocalData.envelope Sensors.law Gain.law readKnowledge

variable [IsGalois ℚ K]

theorem ordinary {C : ℕ} {E F : ℝ} {s : Scale Q.q sa} (test : TestAt Q s C E)
    (ok : Ready Q (C+0) s) (he : 0 ≤ E)
    (hf : thresholdArea (Module.finrank ℚ K) E 0 + 2*depth (C+0) s.m + 2 ≤ F)
    (g : Gal(K/ℚ)) :
    volume (highFull s g F) ≤
      ENNReal.ofReal (required (Module.finrank ℚ K) E 0 + 2) := by
  obtain ⟨A,_,_,H,i,J,hPF,hred,L,_,_,ι,_,n,_,V,a,y,adm,narrow,β,f,det,expensive⟩ := test
  by_contra! high
  have hd : 0 < Module.finrank ℚ K := Module.finrank_pos
  obtain ⟨w⟩ := analytic_area Q (C := C) (j := 0) ok g⁻¹ he (le_refl 0)
    (debit ok.tall hd he le_rfl)
    (full_to_core hf (required_pos hd he le_rfl).le (by rwa [inv_inv])) H i hPF adm narrow 1 le_rfl
  exact (under_ten s).not_ge (expensive.trans (w.joint hred f det))

/-- No additional bound on the number of components of L is assumed. -/
theorem eventual (Q : DigitPrime K) (hq : 1000000 ≤ Q.q) :
    ∃ C : ℕ, ∃ E : ℝ, 0 < E ∧ ∀ᶠ z in Varying.horizon Q.q,
      volume (fullSet K z.2 ((6*(C:ℝ)+3)*log z.2.m)) ≤ ENNReal.ofReal
        ((((E+4*(Module.finrank ℚ K:ℝ)+13)*Module.finrank ℚ K)+2)*Module.finrank ℚ K) := by
  obtain ⟨C,E,he,later⟩ := Horizon.fixed Q hq
  let d := Module.finrank ℚ K
  refine ⟨C,E,he,?_⟩
  filter_upwards [later,Varying.ready Q (C+0),Varying.tl.eventually
    (eventually_ge_atTop (thresholdArea d E 0+2))] with z test ok enough
  have hd : 0 < d := Module.finrank_pos
  refine group_bound _ (by positivity) (fun g => ?_)
  have fit : thresholdArea d E 0 + 2*depth (C+0) z.2.m + 2 ≤
      (6*(C:ℝ)+3)*log z.2.m := by
    unfold depth
    push_cast
    linarith only [enough]
  simpa only [required_eq,add_zero] using ordinary test ok he.le fit g

theorem volume_bound (Q : DigitPrime K) (hq : 1000000 ≤ Q.q) :
    ∃ (D B : ℕ) (A W : ℝ), 0 < D ∧ 0 < A ∧ 0 < W ∧ Varying.FullControl K Q.q D B A W := by
  obtain ⟨C,E,he,h⟩ := eventual Q hq
  have hd : 0 < Module.finrank ℚ K := Module.finrank_pos
  obtain ⟨B,D,large⟩ := Varying.cutoff h
  refine ⟨D+1,max 3 B,6*(C:ℝ)+3,((((E+4*(Module.finrank ℚ K:ℝ)+13)*Module.finrank ℚ K)+2)*
    Module.finrank ℚ K),by omega,by positivity,by positivity,?_⟩
  intro P s hb hd
  obtain ⟨h3,hb'⟩ := max_le_iff.mp hb
  have h3' : (3:ℝ) ≤ s.m := by exact_mod_cast (h3.trans s.b_le_m)
  have hl : 1 ≤ log s.m := (le_log_iff_exp_le (by linarith)).mpr (exp_one_lt_three.le.trans h3')
  exact large s hb' ((pow_le_pow_right₀ hl (Nat.le_succ _)).trans hd)

#print axioms ordinary
#print axioms eventual
#print axioms volume_bound
end OrbArithmetic.Horizon
