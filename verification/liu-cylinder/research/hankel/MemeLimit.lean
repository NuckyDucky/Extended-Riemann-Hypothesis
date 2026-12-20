import MemeFrame

/-!
The original π-hat is a value of a continuous real function. This file
locates the nearby preimage of π and establishes monotonicity on the
whole interval to its right. No assertion that π-hat equals π is used.
-/
noncomputable section
namespace FieldTarget.CylinderThesis.MemeFrame
open SuperZeta.Meme Set Filter Topology

def upper (x : ℝ) := plusRoot (numerator x) (denominator x)

theorem upper_e : upper (Real.exp 1) = piHat := rfl

theorem continuous_upper : Continuous upper := by
  have num : Continuous (fun x => 3 * denominator x - numerator x +
      Real.sqrt (discriminant (numerator x) (denominator x))) := by
    unfold discriminant numerator denominator
    fun_prop
  have den : Continuous (fun x => 2 * (numerator x - denominator x)) := by
    unfold numerator denominator
    fun_prop
  exact num.div den (fun x => mul_ne_zero (by norm_num : (2:ℝ) ≠ 0)
    (coefficient_difference_pos x).ne')

private theorem sign_of_root {x y : ℝ} (hx : 5/2 ≤ x) (hy : 3 ≤ y) :
    0 < 2 * (numerator x - denominator x) * y + (numerator x - 3*denominator x) := by
  have h := mul_nonneg (coefficient_difference_pos x).le (sub_nonneg.mpr hy)
  unfold numerator denominator at *
  nlinarith only [h, hx, sq_nonneg (x-5/2)]

private theorem rising {x u v : ℝ} (hx : 5/2 ≤ x) (hu : 3 ≤ u) (h : u < v) :
    quadratic (numerator x) (denominator x) u <
      quadratic (numerator x) (denominator x) v := by
  have hpos := add_pos (sign_of_root hx hu)
    (mul_pos (coefficient_difference_pos x) (sub_pos.mpr h))
  unfold quadratic
  linarith only [mul_pos (sub_pos.mpr h) hpos]

theorem upper_of_zero {x y : ℝ} (hx : 5/2 ≤ x) (hy : 3 ≤ y)
    (h : quadratic (numerator x) (denominator x) y = 0) : upper x = y := by
  have hc := completed_square (numerator x) (denominator x) y
  rw [h, mul_zero, eq_comm, sub_eq_zero] at hc
  rw [upper, plusRoot, ← hc, Real.sqrt_sq (sign_of_root hx hy).le]
  apply (div_eq_iff (mul_ne_zero (by norm_num) (coefficient_difference_pos x).ne')).mpr
  ring

private theorem compare_ratio {x y : ℝ} (hx : 5/2 ≤ x) (h : x < y) :
    numerator y * (numerator x - denominator x) <
      numerator x * (numerator y - denominator y) := by
  have hf : 0 < 212505*x*y-333095*(x+y)+432252 := by
    nlinarith only [hx, h, mul_nonneg (sub_nonneg.mpr hx)
      (sub_nonneg.mpr (hx.trans h.le))]
  unfold numerator denominator
  linarith only [mul_pos (sub_pos.mpr h) hf]

theorem upper_decreasing : StrictAntiOn upper (Ici (5/2)) := by
  intro x hx y _ h
  have px := slope_pos x
  have py := slope_pos y
  have rx := reciprocal x
  have ry := reciprocal y
  have hc := compare_ratio (mem_Ici.mp hx) h
  have ha := coefficient_difference_pos x
  have hb := coefficient_difference_pos y
  have hd : P y < P x := by
    by_contra! hg
    have hpos := mul_nonneg (sub_nonneg.mpr hg) (show 0 ≤ P x * P y + 1 by positivity)
    have hstrict := mul_pos (mul_pos px py) (sub_pos.mpr hc)
    have hnon := mul_nonneg (mul_pos ha hb).le hpos
    have he : 0 = (numerator x - denominator x)*(numerator y - denominator y) *
        ((P y-P x)*(P x*P y+1)) +
        4*(P x*P y)*(numerator x*(numerator y-denominator y)-
          numerator y*(numerator x-denominator x)) := by
      linear_combination (numerator y - denominator y)*P y*rx -
        (numerator x - denominator x)*P x*ry
    linarith only [hnon,hstrict,he]
  change 2 * upper y + 3 < 2 * upper x + 3 at hd
  linarith

def leftEnd : ℝ := 2.71828182845904523513392707074057
def rightEnd : ℝ := 2.71828182845904523513392707074058

theorem crossing :
    ∃ x ∈ Icc leftEnd rightEnd, upper x = Real.pi ∧
      2.2636040061208/10^19 < Real.exp 1 - x ∧
      Real.exp 1 - x < 2.2636040061210/10^19 := by
  have hl : 5/2 ≤ leftEnd := by norm_num [leftEnd]
  have hr : leftEnd ≤ rightEnd := by norm_num [leftEnd,rightEnd]
  have hpi : 3 ≤ Real.pi := by linarith only [pi_bounds.1]
  let f (x : ℝ) := quadratic (numerator x) (denominator x) Real.pi
  have hleft : f leftEnd < 0 := by
    apply (rising hl hpi pi_bounds.2).trans
    norm_num [quadratic,numerator,denominator,leftEnd]
  have hright : 0 < f rightEnd := by
    apply lt_trans _ (rising (hl.trans hr) (by norm_num) pi_bounds.1)
    norm_num [quadratic,numerator,denominator,rightEnd]
  have hf : Continuous f := by unfold f quadratic numerator denominator; fun_prop
  obtain ⟨x,hx,hzero⟩ := intermediate_value_Icc hr hf.continuousOn
    (show (0:ℝ) ∈ Icc (f leftEnd) (f rightEnd) from ⟨hleft.le,hright.le⟩)
  refine ⟨x,hx,upper_of_zero (hl.trans hx.1) hpi hzero,?_⟩
  unfold leftEnd rightEnd at hx
  constructor <;> linarith only [hx.1, hx.2, exp_one_bounds.1, exp_one_bounds.2]

theorem unique_crossing :
    ∃! x, 5/2 ≤ x ∧ upper x = Real.pi := by
  obtain ⟨x,hx,hy,_⟩ := crossing
  have hx' := le_trans (show 5/2 ≤ leftEnd by norm_num [leftEnd]) hx.1
  exact ⟨x,⟨hx',hy⟩,fun y h => upper_decreasing.injOn h.1 hx' (h.2.trans hy.symm)⟩

/-- Invert the quartic as a quadratic in its input x. -/
def ia (y : ℝ) := 310*y^2 - 775
def ib (y : ℝ) := 579*y^2 + 1371*y + 609
def ic (y : ℝ) := 277*y^2 + 2149*y + 2531
def delta (y : ℝ) := ib y ^ 2 - 4*ia y*ic y
def rightInput (y : ℝ) := (ib y + Real.sqrt (delta y)) / (2*ia y)

theorem quadratic_in_x (x y : ℝ) :
    quadratic (numerator x) (denominator x) y = ia y*x^2 - ib y*x + ic y := by
  unfold quadratic numerator denominator ia ib ic
  ring

theorem ia_pos {y : ℝ} (h : 3 ≤ y) : 0 < ia y := by
  unfold ia
  nlinarith

theorem right_branch {y : ℝ} (h : y ∈ Icc 3 (16/5)) :
    5/2 < rightInput y ∧ upper (rightInput y) = y := by
  have ha := ia_pos h.1
  have hs : ia y*(5/2)^2-ib y*(5/2)+ic y < 0 := by
    unfold ia ib ic
    nlinarith only [h.1,h.2,mul_nonneg (sub_nonneg.mpr h.2)
      (show 0 ≤ 16/5+y by linarith only [h.1])]
  have he : (2*ia y*(5/2)-ib y)^2 < delta y := by
    unfold delta
    linarith only [mul_neg_of_pos_of_neg ha hs]
  have hsq := Real.sq_sqrt ((sq_nonneg _).trans he.le)
  have hx : 5/2 < rightInput y := by
    rw [rightInput,lt_div_iff₀ (by positivity)]
    nlinarith only [hsq,he, Real.sqrt_nonneg (delta y)]
  refine ⟨hx,upper_of_zero hx.le h.1 ?_⟩
  rw [quadratic_in_x, rightInput]
  field_simp
  unfold delta at hsq ⊢
  linarith only [hsq]

theorem continuousAt_right {y : ℝ} (h : 3 ≤ y) : ContinuousAt rightInput y := by
  have num : Continuous (fun u => ib u + Real.sqrt (delta u)) := by
    unfold delta ia ib ic
    fun_prop
  have den : Continuous (fun u => 2*ia u) := by unfold ia; fun_prop
  exact num.continuousAt.div den.continuousAt (mul_ne_zero (by norm_num) (ia_pos h).ne')

theorem pi_right : Real.pi ∈ Icc (3:ℝ) (16/5) := by
  constructor <;> linarith only [pi_bounds.1,pi_bounds.2]

theorem right_pi :
    upper (rightInput Real.pi) = Real.pi ∧
      2.2636040061208/10^19 < Real.exp 1 - rightInput Real.pi ∧
      Real.exp 1 - rightInput Real.pi < 2.2636040061210/10^19 := by
  obtain ⟨x,hx,hy,hz⟩ := crossing
  have h := right_branch pi_right
  have he := upper_decreasing.injOn (mem_Ici.mpr h.1.le)
    (mem_Ici.mpr (le_trans (show 5/2 ≤ leftEnd by norm_num [leftEnd]) hx.1))
    (h.2.trans hy.symm)
  rwa [he, and_iff_right hy]

end FieldTarget.CylinderThesis.MemeFrame
