import CylinderMotionReturn
import CylinderCornerResolved

namespace PrimeHorn.InnerPaint
open Finset
noncomputable section
set_option maxRecDepth 30000
set_option maxHeartbeats 40000000

/-- Keep the signed A-C contrast, since the absolute variation cannot
distinguish the two orientations of a swap. -/
def ACweight (p : ℕ) : ℝ :=
  Real.log p*((chronologicalCorner p 0).imJ-(chronologicalCorner p 2).imJ:ℤ)

def ACshell (m : ℕ) : ℝ := ∑ p ∈ motionShell m, ACweight p

theorem AC_entry {p : ℕ} (hp : p.Prime) (ho : p%2=1) :
    ACshell p-ACshell (p-1) = ACweight p := by
  unfold ACshell
  rw [odd_entry hp ho,Finset.sum_insert (entry_not_in_old hp)]
  ring

theorem opposite_oriented_swaps :
    ACshell 827-ACshell 826 = 2*Real.log 827 ∧
    ACshell 839-ACshell 838 = -2*Real.log 839 := by
  obtain ⟨a,_,c,d,_,f⟩ := swap_827_839_channels
  constructor
  · calc
      ACshell 827 - ACshell 826 = ACweight 827 :=
        AC_entry (p := 827) (by decide) (by decide)
      _ = 2 * Real.log 827 := by
        rw [ACweight,a,c]
        norm_num <;> ring
  · calc
      ACshell 839 - ACshell 838 = ACweight 839 :=
        AC_entry (p := 839) (by decide) (by decide)
      _ = -2 * Real.log 839 := by
        rw [ACweight,d,f]
        norm_num <;> ring

theorem oriented_moments_distinct :
    0 < ACshell 827-ACshell 826 ∧ ACshell 839-ACshell 838 < 0 := by
  rw [opposite_oriented_swaps.1,opposite_oriented_swaps.2]
  constructor
  · positivity
  · exact mul_neg_of_neg_of_pos (by norm_num) (Real.log_pos (by norm_num))

end
end PrimeHorn.InnerPaint

#print axioms PrimeHorn.InnerPaint.AC_entry
#print axioms PrimeHorn.InnerPaint.opposite_oriented_swaps
#print axioms PrimeHorn.InnerPaint.oriented_moments_distinct
