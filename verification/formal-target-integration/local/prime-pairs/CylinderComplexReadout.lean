import CylinderTriplePaint
import CylinderIntegerPlanes

/-! How the two readings connect to the actual field and to the display shell. -/
namespace FieldTarget.PrimePairs.TwistPaint
open PrimeHorn MinimalCompositum Finset
open scoped Quaternion
noncomputable section

def normalRead (a q : ℍ[ℝ]) : ℝ := a.imI*q.imI+a.imJ*q.imJ+a.imK*q.imK

theorem no_third_coordinate (q : ℍ[ℝ]) :
    normalRead normalN q + normalRead normalM q + normalRead normalO q = 0 := by
  simp [normalRead,normalN,ell,normalM,normalO]
  ring

theorem three_readings (q : ℍ[ℝ]) :
    normalRead normalN q = (q.imI-q.imJ)/Real.sqrt 2 ∧
    normalRead normalM q = -(q.imI+q.imK)/Real.sqrt 2 ∧
    normalRead normalO q = (q.imJ+q.imK)/Real.sqrt 2 := by
  have hh : Real.sqrt 2 / 2 = 1/Real.sqrt 2 := by
    have h := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
    apply (eq_div_iff (show Real.sqrt 2 ≠ 0 by positivity)).mpr
    nlinarith only [h]
  simp [normalRead,normalN,ell,normalM,normalO,hh]
  exact ⟨by ring,by ring,by ring⟩

theorem common_scale_balance (w x y z : ℤ) (r : ℝ)
    (h : let q : ℍ[ℝ] := ⟨r*w,r*x,r*y,r*z⟩
         size2 (along q) = size2 (across q)) :
    (⟨r*w,r*x,r*y,r*z⟩ : ℍ[ℝ]) = 0 := by
  by_cases hr : r = 0
  · subst r
    apply Quaternion.ext <;> simp
  dsimp only at h
  rw [(two_energies _).1,(two_energies _).2] at h
  dsimp at h
  have h₁ : (6:ℝ)*(w:ℝ)^2 + 2*((x:ℝ)+y-z)^2 = 3*((x:ℝ)-y)^2 + ((x:ℝ)+y+2*z)^2 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hr)
    linarith only [h]
  have h₂ : 6*w^2+2*(x+y-z)^2 = 3*(x-y)^2+(x+y+2*z)^2 := by exact_mod_cast h₁
  obtain ⟨rfl,rfl,rfl,rfl⟩ := equal_integer_energies w x y z h₂
  apply Quaternion.ext <;> simp

theorem along_field_window (P : PlaceChoices) {m : ℕ} (hm : 46 ≤ m) :
    (∑ p ∈ shell m,
      let z := along (twist p (2 * signedPrimeCoefficient P p * Real.log p))
      z.re + Real.sqrt 3 * z.im) = score (weight CommutatorField Upper) m := by
  refine sum_congr rfl (fun p hp => ?_)
  dsimp only
  rw [← along_score,field_read P hm hp]

theorem transverse_is_contrast (a b c d : ℝ) :
    size2 (across (fourMass a b c d)) = 4*((b-c)^2+(c-d)^2+(d-b)^2)/3 := by
  rw [(aggregate_energy _ _ _ _).2]
  ring

theorem transverse_larger {a b c d : ℝ} (ha : 0 < a) (hab : a < -b)
    (h₀ : 0 < b+c+d) (h₁ : b+c+d < d) :
    size2 (along (fourMass a b c d)) < size2 (across (fourMass a b c d)) := by
  rw [(aggregate_energy _ _ _ _).1,(aggregate_energy _ _ _ _).2]
  have e₁ := mul_pos (sub_pos.mpr hab) (show 0 < -b+a by linarith)
  have e₂ := mul_pos (sub_pos.mpr h₁) (show 0 < d+(b+c+d) by linarith)
  nlinarith only [e₁,e₂,sq_nonneg c,sq_nonneg d]

theorem transverse_larger_131 :
    size2 (along (wholePaint 131)) < size2 (across (wholePaint 131)) := by
  rw [shell131_quaternion]
  have h₁ := Real.log_lt_log (by norm_num : (0:ℝ) < 73)
    (by norm_num : (73:ℝ) < 101^2)
  have h₂ := Real.log_lt_log (by norm_num : (0:ℝ) < 127)
    (by norm_num : (127:ℝ) < 101^2)
  have h₃ := Real.log_lt_log (by norm_num : (0:ℝ) < 101^2)
    (by norm_num : (101:ℝ)^2 < 127*71*131)
  rw [Real.log_pow] at h₁ h₂
  rw [Real.log_pow,Real.log_mul (by norm_num) (by norm_num),
    Real.log_mul (by norm_num) (by norm_num)] at h₃
  push_cast at h₁ h₂ h₃
  exact transverse_larger (by linarith [Real.log_pos (by norm_num : (1:ℝ)<73)])
    (by linarith only [h₁]) (by linarith only [h₃]) (by linarith only [h₂])

end
end FieldTarget.PrimePairs.TwistPaint

#print axioms FieldTarget.PrimePairs.TwistPaint.no_third_coordinate
#print axioms FieldTarget.PrimePairs.TwistPaint.three_readings
#print axioms FieldTarget.PrimePairs.TwistPaint.common_scale_balance
#print axioms FieldTarget.PrimePairs.TwistPaint.along_field_window
#print axioms FieldTarget.PrimePairs.TwistPaint.transverse_is_contrast
#print axioms FieldTarget.PrimePairs.TwistPaint.transverse_larger
#print axioms FieldTarget.PrimePairs.TwistPaint.transverse_larger_131
