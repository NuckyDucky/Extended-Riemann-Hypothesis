import StripCeiling
import HorizonArea

/-!
## From actual prime weight to a bound on its total logarithmic area

The same logarithmic height works for the untrimmed prime sum.
The degree-dependent width of the region is the only change.
The radius calculation follows the local RateBudget bound.
-/
noncomputable section
namespace OrbArithmetic.Rungs
open Filter Real NumberField FieldTarget
open OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis
open Primes Activation Activation.High Activation.Extraction Activation.LowSensors
open OrbArithmetic.Windows OrbArithmetic.Points
open PrimeOrb.Strips
open scoped Topology Classical
set_option linter.concreteInstances false
set_option maxRecDepth 6000
set_option maxHeartbeats 1200000
open MeasureTheory

variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
  {Q : DigitPrime K} {sa : ScaleParams}

attribute [local instance] Mask.law LocalData.envelope Sensors.law Gain.law readKnowledge


lemma bill {W E τ : ℝ} {k : ℕ} {m : ℝ} (hm : 100 ≤ m) (hw : 0 < W) :
    E+reserve (W/((fineRadius k m hm).inner/2)) τ ≤
      E+1+τ+log (16000*(W+1))+2*depth k m := by
  let r := fineRadius k m hm
  let L := W
  have hL : 0 < L := hw
  have hr := r.inner_pos
  have cmp : 8 * (L/(r.inner/2)+1) ≤ 16 * (L+1)/r.inner := by
    rw [div_div_eq_mul_div, mul_add,← mul_div_assoc,le_div_iff₀ hr,add_mul,div_mul_cancel₀ _ hr.ne']
    linarith only [r.inner_small]
  have pay := log_le_log (by positivity) cmp
  rw [log_div (by positivity) hr.ne'] at pay
  have eq : log r.inner = -2*depth k m - log 1000 := by
    change log (exp (-(depth k m))^2 / 1000) = _
    rw [log_div (by positivity) (by norm_num),log_pow,log_exp]
    push_cast
    ring
  have split : log (16000*(L+1)) = log (16*(L+1)) + log 1000 := by
    rw [← log_mul (by positivity) (by norm_num)]
    congr 1
    ring
  change E + (1+τ+log (8*(L/(r.inner/2)+1))) ≤ E+1+τ+log (16000*(L+1))+2*depth k m
  linarith only [pay,eq,split]


omit [IsGalois ℚ K] in
lemma space {s : Scale Q.q sa} {E R W : ℝ}
    (h : (E+R)*(Module.finrank ℚ K) + 1/(s.m:ℝ)^2 < W) :
    s.m*Q.c+E+R < s.m*(s.core.logLength/(Module.finrank ℚ K)) + W/(Module.finrank ℚ K) := by
  have hd : 0 < (Module.finrank ℚ K:ℝ) := by exact_mod_cast Module.finrank_pos
  have hm : 0 < (s.m:ℝ) := by exact_mod_cast s.m_pos
  have trim := mul_le_mul_of_nonneg_left s.regL.core_length hm.le
  have eq : Q.c*(Module.finrank ℚ K:ℝ) = log Q.q := div_mul_cancel₀ _ hd.ne'
  have co : (s.m:ℝ)*(1/(s.m:ℝ)^3) = 1/(s.m:ℝ)^2 := by field_simp
  rw [← mul_div_assoc,← add_div,lt_div_iff₀ hd]
  rw [add_mul,add_mul,mul_assoc,eq]
  linarith only [trim,h,co]

def Actual {q : ℕ} (K : Type) [Field K] [NumberField K]
    (s : Scale q sa) (F W : ℝ) : Prop :=
  ∀ g : Gal(K/ℚ),
    volume (spike s (Module.finrank ℚ K) (primeWeight g) F) < ENNReal.ofReal W ∧
    volume (highFull s g (F+2)) ≤ ENNReal.ofReal (W+2)

theorem region {s : Scale Q.q sa} {C j : ℕ} {E T R W p σ F : ℝ}
    (ok : Ready Q (C+j) s) (he : 0 ≤ E)
    (hw : 0 < W) (mode : Plan (Module.finrank ℚ K) R p) (hr : 1 ≤ R) (hs : 0 ≤ σ)
    (enough : (E+R)*(Module.finrank ℚ K) + 1/(s.m:ℝ)^2 < W)
    (fit : E+1+σ+log (16000*(W+1))+2*depth (C+j) s.m ≤ F)
    (test : Horizon.PriceTest Q s C E T)
    (gap : 1/(s.m:ℝ)^j + 1/(s.b:ℝ)^39 + exp (-σ) + p < T) :
    Actual K s F W := by
  intro g
  have small : volume (spike s (Module.finrank ℚ K) (primeWeight g) F) < ENNReal.ofReal W := by
    by_contra! high
    exact gap.not_ge (cap ok he hw mode hr hs (space enough)
      ((bill ok.tall hw).trans fit) test g high)
  refine ⟨small,?_⟩
  by_contra! high
  exact small.not_ge (full_to_core le_rfl hw.le high)

omit [IsGalois ℚ K] in
theorem Actual.excess {q : ℕ} {s : Scale q sa} {F W : ℝ} (h : Actual K s F W)
    (hb : F ≤ s.b) (g : Gal(K/ℚ)) (ex : s.Excess g) :
    sa.c^2 * log s.m ≤ sa.c * ⌈sa.c*log s.m⌉₊ ∧
    sa.c * ⌈sa.c*log s.m⌉₊ ≤ sa.c * s.H.card ∧
    sa.c * s.H.card ≤ s.H.logLength ∧ s.H.logLength < W := by
  have band := band_volume (s:=s) (d:=Module.finrank ℚ K) (w:=primeWeight g⁻¹) (F:=F)
    (fun y hy => (add_le_add le_rfl (div_le_div_of_nonneg_right hb (Nat.cast_nonneg _))).trans
      (ex y hy))
  have room : sa.c * s.H.card ≤ s.H.logLength := by
    calc
      _ = ∑ _ ∈ s.H.intervals, sa.c := by
        rw [Finset.sum_const,nsmul_eq_mul,mul_comm]
        rfl
      _ ≤ _ := Finset.sum_le_sum s.regH.length
  refine ⟨?_,mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr (Nat.ceil_le.mpr s.regH.le_card)) sa.c_pos.le,room,?_⟩
  · rw [sq,mul_assoc]
    exact mul_le_mul_of_nonneg_left (Nat.le_ceil _) sa.c_pos.le
  · exact lt_of_not_ge fun h' =>
      (h g⁻¹).1.not_ge ((ENNReal.ofReal_le_ofReal h').trans band)

#print axioms bill
#print axioms space
#print axioms region
#print axioms Actual.excess
end OrbArithmetic.Rungs
