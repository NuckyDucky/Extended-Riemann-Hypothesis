import WidthPoint

/-! ## Pass to the full log-weighted prime band -/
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



open MeasureTheory

open FieldTarget.AxisInterior
open OrbArithmetic.Varying
variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]

lemma threshold_pos (d : ℕ) {E : ℝ} (he : 0 < E) : 0 < threshold d E := by
  have hr : 1 ≤ (8:ℝ) * max 1 (2*((d:ℝ)*E)) :=
    one_le_mul_of_one_le_of_one_le (by norm_num) (le_max_left ..)
  exact add_pos_of_pos_of_nonneg (by positivity) (log_nonneg hr)

/-- Pointwise bound for the full fundamental band. The core supplied by the
input scale can be arbitrary. Two auxiliary cores are used only in the proof. -/
theorem ordinary_bound (Q : DigitPrime K) (hq : 1000000 ≤ Q.q) :
    ∃ (D B : ℕ) (A W : ℝ), 0 < D ∧ 0 < A ∧ 0 < W ∧
      ∀ {P : ScaleParams} (s : Scale Q.q P), B ≤ s.b → (log s.m)^D ≤ s.b →
        s.L.card ≤ s.m^95 → volume (fullSet K s (A*log s.m)) ≤ ENNReal.ofReal W := by
  obtain ⟨B,D,E,he,good⟩ := all_windows Q hq
  let d := Module.finrank ℚ K
  let M := threshold d E
  have hM : 0 < M := threshold_pos d he
  have hd : 0 < d := Module.finrank_pos
  let W := ((d:ℝ)*E)*classes K
  have hW : 0 ≤ W := by unfold W;positivity
  refine ⟨D+1,max B 48,M+103,W+2*d,by omega,by positivity,by positivity,?_⟩
  intro P s hb hlog count
  obtain ⟨hs,hb48⟩ := max_le_iff.mp hb
  have hm := hb48.trans s.b_le_m
  have hm48 : (48:ℝ) ≤ s.m := by exact_mod_cast hm
  have hl : 1 ≤ log s.m := (le_log_iff_exp_le (by linarith)).mpr
    (by linarith only [exp_one_lt_three,hm48])
  obtain ⟨I,O,ri,ro,stable⟩ := nested s.b_ge hm s.b_le_m s.regL.fundamental
    s.regL.subset count
  obtain ⟨U,_,small,out⟩ := good (changeCore s O ro) hs
    ((pow_le_pow_right₀ hl (Nat.le_succ _)).trans hlog)
  have cap : volume (exceptions K (changeCore s I ri) (M+101*log s.m)) ≤
      ENNReal.ofReal W := by
    refine (measure_mono ?_).trans small
    intro z hz
    obtain ⟨g,hz⟩ := Set.mem_iUnion.mp hz
    by_contra h
    exact (inner_point s ri ro stable (out z h) hz.1 g).not_ge hz.2
  exact Points.transfer (s := changeCore s I ri) (G := (M+103)*log s.m)
    (by linarith only [hl,le_mul_of_one_le_right hM.le hl]) hW cap

#print axioms threshold_pos
#print axioms ordinary_bound
end OrbArithmetic.Width.Intervals
