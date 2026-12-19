import HelixOpeningCount

/-! A reading at an arbitrary offset, using the two integer channels. -/
noncomputable section
namespace FieldTarget.CylinderThesis.Ellipse.Corners.Census
open Finset ArithmeticFunction
variable {N d m t : ℕ}


open Crossing
variable {ps : List ℕ}

def pairMass (z : ℤ × ℤ) := z.1 + 2*z.2
def pairDiff (z : ℤ × ℤ) := z.1 - z.2

theorem channels_determine {v w : ℤ × ℤ}
    (hm : pairMass v = pairMass w) (hd : pairDiff v = pairDiff w) : v = w := by
  unfold pairMass at hm
  unfold pairDiff at hd
  apply Prod.ext <;> omega

theorem lift_add (e k : Fin d → ℕ) :
    liftExp (fun i => e i + k i) = liftExp e + k := by
  funext i
  simp [liftExp,add_right_comm]

theorem read_shift (hi : independent ps) (hN : 0 < N) {r : Mark ps.length}
    (hr : r ∈ marks ps.length N) (j : Fin ps.length → ℕ) :
    pairMass (draw N r j) * (weight r.1 : ℤ) = 2*(N:ℤ) * weight (r.1+j) ∧
    pairDiff (draw N r j) = chi (weight (r.1+j)) * r.2 := by
  obtain ⟨a,e,_,hf,hm,rfl⟩ := from_mark hi hN hr
  rw [draw_eq hi hf e hm]
  change mass (scale ps j*(scale ps e*a)) * (weight (liftExp e) : ℤ) =
      2*(N:ℤ) * weight (liftExp e+j) ∧
    diff (scale ps j*(scale ps e*a)) = chi (weight (liftExp e+j)) * diff a
  rw [(after hi hf e j).1,(after hi hf e j).2,← lift_add,weight_lift,weight_lift,
      ← hm,(grid hi hf e).2]
  constructor
  · unfold height
    ring
  · simp only [weight,chi_prod,liftExp,chi_succ,factor]

theorem move_cross {u v j : Fin d → ℕ} (h : ∀ i, j i ≠ 0 → u i = v i) :
    weight (u+j) * weight v = weight (v+j) * weight u := by
  unfold weight
  rw [← prod_mul_distrib,← prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  by_cases hi : j i = 0
  · simp [hi,mul_comm]
  · simp [h i hi]

#print axioms read_shift
#print axioms move_cross
end FieldTarget.CylinderThesis.Ellipse.Corners.Census
