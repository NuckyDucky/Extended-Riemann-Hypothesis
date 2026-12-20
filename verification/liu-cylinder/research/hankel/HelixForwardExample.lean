import HelixForward

/-! All four readings for two explicit lattice shells. -/
noncomputable section
namespace FieldTarget.CylinderThesis.Ellipse.Corners.Census
open Finset ArithmeticFunction
variable {N d m t : ℕ}


open Crossing

def exampleCounts (v : ℤ) (j : Fin 3 → ℕ) : ℤ × ℤ :=
  let m := height (![10,4,2] + j) * 4
  let s := factor (![10,4,2] + j) * v
  ((m+2*s)/3,(m-s)/3)

theorem counts_at {p n v : ℤ} (hn : scale [2,3,29] ![10,4,2]*p = n)
    (hp : free [2,3,29] p) (hs : diff p = v ∧ mass p = 4) (j : Fin 3 → ℕ) :
    observe [2,3,29] n j = exampleCounts v j := by
  subst n
  have hc := after axes_2_3_29 hp ![10,4,2] j
  dsimp only at hc
  rw [observe,← invert,hc.1,hc.2,hs.1,hs.2]
  rfl

theorem counts_example (j : Fin 3 → ℕ) :
    observe [2,3,29] 906826752 j = exampleCounts (-2) j ∧
    observe [2,3,29] 4115598336 j = exampleCounts 4 j ∧
    (observe [2,3,29] 906826752 j).1 = (observe [2,3,29] 4115598336 j).2 := by
  have h : scale [2,3,29] ![10,4,2] = 69755904 := by
    unfold scale
    change (∏ i : Fin 3, ((([2,3,29] : List ℕ).get i : ℤ) ^ (![10,4,2] : Fin 3 → ℕ) i)) = _
    rw [Fin.prod_univ_three]
    decide +kernel
  have f : free [2,3,29] 13 ∧ free [2,3,29] 59 := by
    constructor <;> intro p hp <;> simp only [List.mem_cons,List.not_mem_nil,or_false] at hp <;>
      rcases hp with rfl|rfl|rfl <;> decide
  refine ⟨counts_at (p:=13) (by rw [h];decide) f.1
      (seed_turn (by decide : Nat.Prime 13) at13) j,
    counts_at (p:=59) (by rw [h];decide) f.2 seed59 j,?_⟩
  exact blind_walk (n:=69755904) (ps:=[2,3,29]) (by decide)
    (by decide) (by decide) (by decide) j

def reports (j : Fin 3 → ℕ) :=
  (observe [2,3,29] 906826752 j,observe [2,3,29] 4115598336 j)

theorem reports_660 :
    reports 0 = ((220,220),(220,220)) ∧
    reports ![12,27,42] = ((44160,44160),(44160,44160)) ∧
    reports ![0,0,1] = ((292,294),(296,292)) ∧
    reports ![12,27,43] = ((45140,45142),(45144,45140)) := by
  have h (j : Fin 3 → ℕ) : reports j = (exampleCounts (-2) j,exampleCounts 4 j) :=
    Prod.ext (counts_example j).1 (counts_example j).2.1
  simp only [h]
  decide +kernel

#print axioms counts_at
#print axioms counts_example
#print axioms reports_660
end FieldTarget.CylinderThesis.Ellipse.Corners.Census
