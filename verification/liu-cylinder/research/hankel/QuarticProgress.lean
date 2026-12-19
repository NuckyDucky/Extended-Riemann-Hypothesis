import StirlingTarget

/-!
A uniform estimate for changes of coordinates on the original quartic.
The step divides a polynomial residual by 1820, a rational upper bound
for the secant slope in the input variable on the indicated arc.
-/
noncomputable section
namespace FieldTarget.CylinderThesis.MemeFrame
open SuperZeta SuperZeta.Meme Set Filter Topology Real

def Q (x y : ℝ) := quadratic (numerator x) (denominator x) y
def horizontal (x r y : ℝ) := ia y * (x+r) - ib y
def vertical (x u v : ℝ) := (numerator x-denominator x)*(u+v) + numerator x-3*denominator x

theorem Q_upper (x : ℝ) : Q x (upper x) = 0 :=
  plusRoot_is_root _ _ (coefficient_difference_pos x).ne'

theorem Q_horizontal (x r y : ℝ) : Q x y - Q r y = (x-r)*horizontal x r y := by
  rw [Q,Q,quadratic_in_x,quadratic_in_x,horizontal]
  ring

theorem Q_vertical (x u v : ℝ) : Q x v - Q x u = (v-u)*vertical x u v := by
  unfold Q quadratic vertical
  ring

theorem horizontal_bounds {x r y : ℝ} (hx : x ∈ arc) (hr : r ∈ arc) (hy : y ∈ band) :
    1760 ≤ horizontal x r y ∧ horizontal x r y ≤ 1810 := by
  obtain ⟨hl,hu⟩ := band_small hy
  have hl' := pow_le_pow_left₀ (by norm_num) hl 2
  have hu' := pow_le_pow_left₀ (by linarith only [hl]) hu 2
  have hlow : 310*3.14^2-775 ≤ ia y := by unfold ia; linarith only [hl']
  have hupp : ia y ≤ 310*3.142^2-775 := by unfold ia; linarith only [hu']
  have hs := add_le_add (arc_small hx).1 (arc_small hr).1
  have ht := add_le_add (arc_small hx).2 (arc_small hr).2
  have hp : 0 ≤ ia y := by linarith only [hlow]
  have h₁ := mul_le_mul hlow hs (by norm_num) hp
  have h₂ := mul_le_mul hupp ht (by linarith only [hs]) (by norm_num)
  unfold horizontal ib
  constructor <;> linarith only [h₁,h₂,hl,hu,hl',hu']

theorem vertical_bounds {x u v : ℝ} (hx : x ∈ arc) (hu : u ∈ band) (hv : v ∈ band) :
    4500 ≤ vertical x u v ∧ vertical x u v ≤ 5000 := by
  obtain ⟨hl,hh⟩ := arc_small hx
  have hl' := pow_le_pow_left₀ (by norm_num) hl 2
  have hh' := pow_le_pow_left₀ (by linarith only [hl]) hh 2
  have hlow : 990 ≤ numerator x - denominator x := by
    unfold numerator denominator; linarith only [hl',hh]
  have hupp : numerator x - denominator x ≤ 1000 := by
    unfold numerator denominator; linarith only [hh',hl]
  have hs := add_le_add (band_small hu).1 (band_small hv).1
  have ht := add_le_add (band_small hu).2 (band_small hv).2
  have h₁ := mul_le_mul hlow hs (by norm_num) (coefficient_difference_pos x).le
  have h₂ := mul_le_mul hupp ht (by linarith only [hs]) (by norm_num)
  unfold vertical
  unfold numerator denominator at h₁ h₂ ⊢
  constructor <;> linarith only [h₁,h₂,hl,hh]

theorem Q_root {y : ℝ} (hy : y ∈ band) : Q (rightInput y) y = 0 := by
  have h := Q_upper (rightInput y)
  rwa [(on_arc hy).2] at h

theorem distance_to_crossing {x : ℝ} (hx : x ∈ arc) :
    2*(π - upper x) ≤ x - rightInput π ∧ x - rightInput π ≤ 3*(π - upper x) := by
  have hy := upper_in_band hx
  have hp : π ∈ band := ⟨by linarith only [anchor.1],le_rfl⟩
  have hr := (on_arc hp).1
  have h₁ := Q_horizontal x (rightInput π) π
  have h₂ := Q_vertical x (upper x) π
  rw [Q_root hp, sub_zero] at h₁
  rw [Q_upper, sub_zero] at h₂
  obtain ⟨h₃,h₄⟩ := horizontal_bounds hx hr hp
  obtain ⟨h₅,h₆⟩ := vertical_bounds hx hy hp
  have hx' := sub_nonneg.mpr hx.1
  have hy' := sub_nonneg.mpr hy.2
  constructor <;> linarith only [h₁,h₂,hx',hy',mul_le_mul_of_nonneg_left h₃ hx',
    mul_le_mul_of_nonneg_left h₄ hx',mul_le_mul_of_nonneg_left h₅ hy',
    mul_le_mul_of_nonneg_left h₆ hy']

def move (x y : ℝ) := x - Q x y/1820

theorem move_control {x y : ℝ} (hx : x ∈ arc) (hy : y ∈ band) (h : rightInput y < x) :
    rightInput y < move x y ∧ move x y < x ∧
    move x y - rightInput y ≤ (x - rightInput y)/16 := by
  have he := Q_horizontal x (rightInput y) y
  rw [Q_root hy, sub_zero] at he
  obtain ⟨hl,hu⟩ := horizontal_bounds hx (on_arc hy).1 hy
  have h₁ := mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr h.le)
  have h₂ := mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr h.le)
  unfold move
  refine ⟨?_,?_,?_⟩ <;> linarith only [he,h,h₁,h₂]

end FieldTarget.CylinderThesis.MemeFrame
