import HelixCodeSeparation

/-! Two turns suffice. The finite table is checked by kernel reduction. -/
noncomputable section
namespace FieldTarget.CylinderThesis.Ellipse.Corners.Census
open Finset ArithmeticFunction
variable {N d m t : ℕ}


/-- The axes are labeled 12, 13, 14, 23, 24, 34.
Add a turn on 12 at visit 1 and another on 34 at visit 2. -/
def fourVisits : Fin 4 → Fin 6 → ℕ :=
  ![![4,1,1,0,0,0],
    ![1,0,0,1,1,3],
    ![0,1,0,1,0,1],
    ![0,0,1,0,1,1]]

theorem fourVisits_cost : wholeTurns fourVisits = 2 := by
  decide +kernel

theorem six_code_count : (countCodes 6 6).length = 112 := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
theorem fourVisits_certificate :
    ((countCodes 6 6).map fun r =>
      List.ofFn (fun l => codeValue r (List.ofFn (fourVisits l)))).Nodup := by
  decide +kernel

theorem two_turns_upper {ps : List ℕ} (hi : independent ps) (hd : ps.length = 6) :
    ∃ p : Fin 4 → Fin ps.length → ℕ, separates ps 6 p ∧ wholeTurns p = 2 := by
  have ready (d : ℕ) (he : d = 6) :
      ∃ p : Fin 4 → Fin d → ℕ, wholeTurns p = 2 ∧
        ((countCodes d 6).map fun r =>
          List.ofFn (fun l => codeValue r (List.ofFn (p l)))).Nodup := by
    subst d
    exact ⟨fourVisits,fourVisits_cost,fourVisits_certificate⟩
  obtain ⟨p,hp,hc⟩ := ready _ hd
  exact ⟨p,separates_of_codes hi (by decide) p hc,hp⟩

/-- Among all four-visit plans on six axes at height 12, the minimum
total number of complete turns across the 24 entries is two. -/
theorem two_turns_minimum {ps : List ℕ} (hi : independent ps) (hd : ps.length = 6) :
    IsLeast {n : ℕ | ∃ p : Fin 4 → Fin ps.length → ℕ, separates ps 6 p ∧ wholeTurns p = n} 2 := by
  refine ⟨two_turns_upper hi hd,?_⟩
  rintro _ ⟨p,hp,rfl⟩
  exact two_turns_lower hi hd hp

#print axioms fourVisits_cost
#print axioms six_code_count
#print axioms fourVisits_certificate
#print axioms two_turns_upper
#print axioms two_turns_minimum
end FieldTarget.CylinderThesis.Ellipse.Corners.Census
