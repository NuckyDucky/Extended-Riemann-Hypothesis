import HelixLonePair

/-! An exact obstruction from counting divisors using an axis. -/
noncomputable section
namespace FieldTarget.CylinderThesis.Ellipse.Corners.Census
open Finset ArithmeticFunction
variable {N d m t : ℕ}


/-- The exponent on i, multiplied by the number of divisor choices
off i. Equivalently, the divisors of the multiplier divisible by p_i. -/
def axisChoices (i : Fin d) (e : Fin d → ℕ) := e i * ∏ j ∈ univ.erase i, (1 + e j)

/-- The split between these two traces depends on just one integer. -/
theorem lone_difference {i : Fin d} {f g : Trace d}
    (hf : model 6 (lone i 2) 6 0 f) (hg : model 6 (lone i 3) 4 8 g) (e : Fin d → ℕ) :
    3*(f e - g e) = 2*(axisChoices i e : ℤ) - 8*chi (axisChoices i e) := by
  rw [mul_sub,hf.2.2.2,hg.2.2.2,level,level,lone_visit,lone_visit]
  have h : chi ((3+e i) * ∏ j ∈ univ.erase i, (1 + e j)) = chi (axisChoices i e) := by
    unfold axisChoices
    rw [chi_mul,chi_mul]
    have he : chi (3 + e i) = chi (e i) := by simp [chi]
    rw [he]
  rw [h]
  unfold axisChoices
  push_cast
  ring

/-- The alias at four divisor choices is exact, even for nonbinary visits. -/
theorem lone_collision {i : Fin d} {f g : Trace d}
    (hf : model 6 (lone i 2) 6 0 f) (hg : model 6 (lone i 3) 4 8 g) (e : Fin d → ℕ) :
    f e = g e ↔ axisChoices i e = 0 ∨ axisChoices i e = 4 := by
  have hh := lone_difference hf hg e
  constructor
  · intro he
    unfold chi at hh
    split_ifs at hh <;> omega
  · rintro (h|h) <;> rw [h] at hh <;> norm_num [chi] at hh <;> omega

def oneStep (i : Fin d) (j : Fin d) : ℕ := if j = i then 1 else 0

theorem hits_oneStep (i : Fin d) : axisChoices i (oneStep i) = 1 := by
  have h : (∏ j ∈ univ.erase i, (1 + oneStep i j)) = 1 :=
    prod_eq_one fun j hj => by simp [oneStep,(mem_erase.mp hj).1]
  rw [axisChoices,h]
  simp [oneStep]

/-- Every successful schedule must escape this collision on every axis. -/
theorem required_hits {ps : List ℕ} (hi : independent ps) {ι : Type*}
    {q : ι → Fin ps.length → ℕ} (hs : separates ps 6 q) (i : Fin ps.length) :
    ∃ l, axisChoices i (q l) ≠ 0 ∧ axisChoices i (q l) ≠ 4 := by
  obtain ⟨f,hf,g,hg,h₁,h₂⟩ := lone_examples hi i
  by_contra! h
  have he : f = g := hs hf hg (funext fun l => (lone_collision h₁ h₂ (q l)).mpr (by
    by_cases hz : axisChoices i (q l) = 0
    · exact Or.inl hz
    exact Or.inr (h l hz)))
  have hh := (lone_collision h₁ h₂ (oneStep i)).mp (congrFun he _)
  rw [hits_oneStep] at hh
  omega

#print axioms lone_difference
#print axioms lone_collision
#print axioms hits_oneStep
#print axioms required_hits
end FieldTarget.CylinderThesis.Ellipse.Corners.Census
