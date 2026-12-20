import LiuMixture

/-!
The oriented second difference of Liu's smooth weight is a positive
mixture of precisely our two-interval tents. Works for each prime
before taking a sum. The integral is compact, including both endpoints.
-/
noncomputable section
namespace FieldTarget.CylinderThesis.TurnPulse.Smooth
open Set Real MeasureTheory intervalIntegral
open Scott.Endpoint (F)

private theorem flip (a b : ℝ) : max 0 (a-b) = max 0 (b-a)+a-b := by
  rcases le_total a b with h|h
  · rw [max_eq_left (sub_nonpos.mpr h),max_eq_right (sub_nonneg.mpr h)]
    ring
  · rw [max_eq_right (sub_nonneg.mpr h),max_eq_left (sub_nonpos.mpr h)]
    ring

theorem reverse_ramps (z : ℝ) {r : ℝ} (h : 0 < r) (hl : r ≤ 1) :
    max 0 (1-r*z) - (1+r)*max 0 (1-z) + max 0 (r-z) = tent r z := by
  rw [Pair.tent_of_depth h hl, flip 1 (r*z), flip 1 z, flip r z]
  ring

theorem reflected_tent {y u : ℝ} (r : ℝ) (hy : 0 < y) (hu : 0 < u) :
    tent r (u/y) = u/y * tent r (y/u) := by
  unfold tent
  rw [mul_max_of_nonneg _ _ (div_pos hu hy).le,mul_zero,
      mul_min_of_nonneg _ _ (div_pos hu hy).le, min_comm (u/y-r)]
  have h₁ : u/y * (y/u-r) = 1-r*(u/y) := by field_simp
  have h₂ : u/y * (1-r*(y/u)) = u/y-r := by field_simp
  rw [h₁,h₂]

theorem second_difference (u : ℝ) {r y : ℝ} (hr : 0 < r) (hl : r ≤ 1) (hy : 0 < y) :
    density u * tent r (u/y) =
      sectionAt (y/r) u - (1+r)*sectionAt y u + r*sectionAt (r*y) u := by
  have h₁ : u/(y/r)=r*(u/y) := by field_simp
  have h₂ : r*max 0 (1-u/(r*y))=max 0 (r-u/y) := by
    rw [mul_max_of_nonneg _ _ hr.le,mul_zero,mul_sub,mul_one]
    have h₃ : r*(u/(r*y))=u/y := by field_simp
    rw [h₃]
  unfold sectionAt
  rw [← reverse_ramps _ hr hl,h₁,← h₂]
  ring

theorem positive_bridge {r y R : ℝ} (hr : 0 < r) (hl : r ≤ 1) (hy : 0 < y)
    (hR : y/r ≤ R) :
    (∫ u in (0:ℝ)..R, density u * tent r (u/y)) =
      F (y/r) - (1+r)*F y + r*F (r*y) := by
  have hY := (le_div_self hy.le hr hl).trans hR
  have hrY := (mul_le_of_le_one_left hy.le hl).trans hY
  have h₁ := (cont_section (y/r)).intervalIntegrable 0 R (μ:=volume)
  have h₂ := ((cont_section y).const_mul (1+r)).intervalIntegrable 0 R (μ:=volume)
  have h₃ := ((cont_section (r*y)).const_mul r).intervalIntegrable 0 R (μ:=volume)
  simp_rw [second_difference _ hr hl hy]
  rw [integral_add (h₁.sub h₂) h₃,integral_sub h₁ h₂,intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
      mixture (div_pos hy hr) hR,mixture hy hY,mixture (mul_pos hr hy) hrY]

#print axioms reflected_tent
#print axioms second_difference
#print axioms positive_bridge
end FieldTarget.CylinderThesis.TurnPulse.Smooth
