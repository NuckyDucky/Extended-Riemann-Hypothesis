import HelixSingleScale

/-! With one axis and a varying height, every offset fails for either individual count. -/
noncomputable section
namespace FieldTarget.CylinderThesis.Ellipse.Corners.Census
open Finset ArithmeticFunction
variable {N d m t : ℕ}



theorem single_left_collision (j : Fin 1 → ℕ) :
    ¬ Set.InjOn (fun g : GridRead 1 => (g j).1) (visibleUpTo [2] 5) := by
  intro h
  by_cases hz : j 0 % 3 = 0
  · apply single_distinct (a:=1) (b:=5) (by decide) (by decide) (by decide)
    apply h (single_visible (m:=1) (by decide) (by decide) (by decide))
      (single_visible (m:=5) (by decide) (by decide) (by decide))
    obtain ⟨ha,hb⟩ := single_values (m:=1) (by decide) j
    obtain ⟨hc,hd⟩ := single_values (m:=5) (by decide) j
    unfold pairDiff at hb hd
    unfold pairMass at ha hc
    simp only [chi] at hb hd
    change (singleRead 1 j).1 = (singleRead 5 j).1
    split_ifs at hb hd <;> omega
  · apply single_distinct (a:=2) (b:=4) (by decide) (by decide) (by decide)
    apply h (single_visible (m:=2) (by decide) (by decide) (by decide))
      (single_visible (m:=4) (by decide) (by decide) (by decide))
    obtain ⟨ha,hb⟩ := single_values (m:=2) (by decide) j
    obtain ⟨hc,hd⟩ := single_values (m:=4) (by decide) j
    unfold pairDiff at hb hd
    unfold pairMass at ha hc
    simp only [chi] at hb hd
    change (singleRead 2 j).1 = (singleRead 4 j).1
    split_ifs at hb hd <;> omega

theorem single_right_collision (j : Fin 1 → ℕ) :
    ¬ Set.InjOn (fun g : GridRead 1 => (g j).2) (visibleUpTo [2] 5) := by
  intro h
  by_cases hz : j 0 % 3 = 0
  · apply single_distinct (a:=2) (b:=4) (by decide) (by decide) (by decide)
    apply h (single_visible (m:=2) (by decide) (by decide) (by decide))
      (single_visible (m:=4) (by decide) (by decide) (by decide))
    obtain ⟨ha,hb⟩ := single_values (m:=2) (by decide) j
    obtain ⟨hc,hd⟩ := single_values (m:=4) (by decide) j
    unfold pairDiff at hb hd
    unfold pairMass at ha hc
    simp only [chi] at hb hd
    change (singleRead 2 j).2 = (singleRead 4 j).2
    split_ifs at hb hd <;> omega
  · apply single_distinct (a:=1) (b:=2) (by decide) (by decide) (by decide)
    apply h (single_visible (m:=1) (by decide) (by decide) (by decide))
      (single_visible (m:=2) (by decide) (by decide) (by decide))
    obtain ⟨ha,hb⟩ := single_values (m:=1) (by decide) j
    obtain ⟨hc,hd⟩ := single_values (m:=2) (by decide) j
    unfold pairDiff at hb hd
    unfold pairMass at ha hc
    simp only [chi] at hb hd
    change (singleRead 1 j).2 = (singleRead 2 j).2
    split_ifs at hb hd <;> omega

#print axioms single_left_collision
#print axioms single_right_collision
end FieldTarget.CylinderThesis.Ellipse.Corners.Census
