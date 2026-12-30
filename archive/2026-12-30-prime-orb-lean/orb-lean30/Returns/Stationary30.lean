import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace OrbStationary30
open Real

/-- In either clock, the coordinate t is 2π/(p-shift). -/
theorem speed (p θ : ℝ) (h : p-θ ≠ 0) :
    HasDerivAt (fun y => 2*π/(p-y)) ((2*π/(p-θ))^2/(2*π)) θ := by
  have r := (hasDerivAt_const θ (2*π)).fun_div ((hasDerivAt_id' θ).const_sub p) h
  convert r using 1
  have hp := Real.pi_pos
  field_simp
  ring

/-- Chain rule and Fermat at a fixed period, with coordinates (E,θ). -/
theorem critical (p θ : ℝ) (h : p-θ ≠ 0)
    (J : ℝ × ℝ → ℝ) (D : ℝ × ℝ →L[ℝ] ℝ)
    (diff : HasFDerivAt J D ((2*π/(p-θ))^2, θ))
    (loc : IsLocalMin (fun y => J ((2*π/(p-y))^2, y)) θ) :
    D (0,1) + (2*π/(p-θ))^3/π * D (1,0) = 0 := by
  have e : HasDerivAt (fun y => (2*π/(p-y))^2) ((2*π/(p-θ))^3/π) θ := by
    convert (speed p θ h).pow 2 using 1
    norm_num
    have hp := Real.pi_pos
    field_simp
  have r := loc.hasDerivAt_eq_zero (diff.comp_hasDerivAt_of_eq θ (e.prodMk (hasDerivAt_id' θ)) rfl)
  have eq (z : ℝ) : D (z,1) = D (0,1)+z*D (1,0) := by
    rw [show (z, (1:ℝ)) = ((0,1) : ℝ × ℝ) + z • ((1,0) : ℝ × ℝ) by simp, map_add, map_smul, smul_eq_mul]
  exact (eq _).symm.trans r

#print axioms speed
#print axioms critical
end OrbStationary30

