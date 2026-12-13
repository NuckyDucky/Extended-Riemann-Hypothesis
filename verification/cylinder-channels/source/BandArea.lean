import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! All coordinates are logarithmic. For a dilation starting at u₀,
E is the translated band log X + log(original band) - u₀ - ℓ.
The parameter u below is the offset from u₀. -/
namespace CylinderBand
open MeasureTheory Set Real
noncomputable section

def visit (l : ℝ) (p : ℕ) := Icc (log p - l) (log p)
def pulse (l : ℝ) (p : ℕ) (w : ℝ) := (visit l p).indicator (fun _ => w)
def reading (S : Finset ℕ) (w : ℕ → ℝ) (l y : ℝ) :=
  ∑ p ∈ S, pulse l p (w p) y
def dilation (S : Finset ℕ) (w : ℕ → ℝ) (l : ℝ) (E : Set ℝ) (u : ℝ) :=
  ∑ p ∈ S, E.indicator (fun _ => w p) (u + (log p - l))
def residual (S : Finset ℕ) (w : ℕ → ℝ) (l c y : ℝ) := reading S w l y - l*c
def areaFn (f : ℝ → ℝ) (y : ℝ) := exp (y/2) * max (f y) 0

variable {E : Set ℝ} {l a b B c g : ℝ} (S : Finset ℕ) (w : ℕ → ℝ)

theorem pulse_int (l : ℝ) (p : ℕ) (v : ℝ) : Integrable (pulse l p v) := by
  exact (integrableOn_const (s := visit l p) measure_Icc_lt_top.ne).integrable_indicator
    measurableSet_Icc

theorem reading_int (l : ℝ) : Integrable (reading S w l) :=
  integrable_finsetSum S fun p _ => pulse_int l p (w p)

theorem shift_visit (hE : MeasurableSet E) (hl : 0 ≤ l) (p : ℕ) (v : ℝ) :
    (∫ u in Icc 0 l, E.indicator (fun _ => v) (u + (log p - l))) =
      ∫ y in E, pulse l p v y := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hl,
    intervalIntegral.integral_comp_add_right (E.indicator (fun _ => v)),
    zero_add, show l + (log p - l) = log p by ring,
    intervalIntegral.integral_of_le (sub_le_self _ hl), ← integral_Icc_eq_integral_Ioc,
    setIntegral_indicator hE,pulse,visit,setIntegral_indicator measurableSet_Icc,inter_comm]

theorem exchange (hE : MeasurableSet E) (hl : 0 ≤ l) :
    (∫ u in Icc 0 l, dilation S w l E u) = ∫ y in E, reading S w l y := by
  have hi (p : ℕ) : IntegrableOn (fun u => E.indicator (fun _ => w p)
      (u + (log p - l))) (Icc 0 l) := by
    let A := (fun u : ℝ => u + (log p - l)) ⁻¹' E
    have hm : MeasurableSet A := hE.preimage (measurable_id.add_const _)
    change IntegrableOn (A.indicator (fun _ => w p)) (Icc 0 l)
    exact (integrableOn_const (s := Icc 0 l) measure_Icc_lt_top.ne).indicator hm
  unfold dilation reading
  rw [integral_finsetSum S (fun p _ => hi p),
    integral_finsetSum S (fun p _ => (pulse_int l p (w p)).integrableOn)]
  exact Finset.sum_congr rfl fun p _ => shift_visit hE hl p (w p)

theorem centered (hE : MeasurableSet E) (hsub : E ⊆ Icc a b) (hl : 0 ≤ l)
    (h : ∀ u ∈ Icc 0 l, B*c+g ≤ dilation S w l E u) :
    l*g + l*c*(B-volume.real E) ≤ ∫ y in E, residual S w l c y := by
  have hf : volume E ≠ ⊤ := ne_of_lt ((measure_mono hsub).trans_lt measure_Icc_lt_top)
  have hd : IntegrableOn (dilation S w l E) (Icc 0 l) := by
    refine integrable_finsetSum S fun p _ => ?_
    let A := (fun u : ℝ => u + (log p - l)) ⁻¹' E
    have hm : MeasurableSet A := hE.preimage (measurable_id.add_const _)
    change IntegrableOn (A.indicator (fun _ => w p)) (Icc 0 l)
    exact (integrableOn_const (s := Icc 0 l) measure_Icc_lt_top.ne).indicator hm
  have H := setIntegral_mono_on (integrableOn_const (C := B*c+g) measure_Icc_lt_top.ne) hd measurableSet_Icc h
  rw [exchange S w hE hl,setIntegral_const,volume_real_Icc_of_le hl,sub_zero,smul_eq_mul] at H
  unfold residual
  rw [integral_sub (reading_int S w l).integrableOn (integrableOn_const hf),
      setIntegral_const,smul_eq_mul]
  linarith only [H]

theorem residual_int (l c a b : ℝ) : IntegrableOn (residual S w l c) (Icc a b) :=
  (reading_int S w l).integrableOn.sub (integrableOn_const measure_Icc_lt_top.ne)

theorem area_int {f : ℝ → ℝ} (hf : IntegrableOn f (Icc a b)) :
    IntegrableOn (areaFn f) (Icc a b) := by
  have hp : IntegrableOn (fun y => max (f y) 0) (Icc a b) := Integrable.pos_part hf
  exact IntegrableOn.continuousOn_mul (by fun_prop) hp isCompact_Icc

theorem positive_transfer (hE : MeasurableSet E) (hsub : E ⊆ Icc a b)
    (hl : 0 ≤ l) (hc : 0 ≤ c) (hb : volume.real E ≤ B)
    (h : ∀ u ∈ Icc 0 l, B*c+g ≤ dilation S w l E u) :
    exp (a/2)*(l*g) ≤ ∫ y in Icc a b, areaFn (residual S w l c) y := by
  have H := centered S w hE hsub hl h
  let f := residual S w l c
  have hf : IntegrableOn f (Icc a b) := residual_int S w l c a b
  have ha := area_int hf
  have h0 : l*g ≤ ∫ y in E, f y :=
    (le_add_of_nonneg_right (mul_nonneg (mul_nonneg hl hc) (sub_nonneg.mpr hb))).trans H
  calc
    _ ≤ exp (a/2) * ∫ y in E, f y := mul_le_mul_of_nonneg_left h0 (exp_pos _).le
    _ = ∫ y in E, exp (a/2) * f y := (integral_const_mul _ _).symm
    _ ≤ ∫ y in E, areaFn f y := by
      apply setIntegral_mono_on (Integrable.const_mul (hf.mono_set hsub) _) (ha.mono_set hsub) hE
      intro y hy
      exact mul_le_mul_of_nonneg_left (le_max_left _ _) (exp_pos _).le |>.trans
        (mul_le_mul_of_nonneg_right (exp_le_exp.mpr (by linarith [(hsub hy).1])) (le_max_right _ _))
    _ ≤ _ := setIntegral_mono_set ha (Filter.Eventually.of_forall fun y =>
      mul_nonneg (exp_pos _).le (le_max_right _ _)) (Filter.Eventually.of_forall fun _ => @hsub _)

end
end CylinderBand

#print axioms CylinderBand.pulse_int
#print axioms CylinderBand.reading_int
#print axioms CylinderBand.shift_visit
#print axioms CylinderBand.exchange
#print axioms CylinderBand.centered
#print axioms CylinderBand.residual_int
#print axioms CylinderBand.area_int
#print axioms CylinderBand.positive_transfer
