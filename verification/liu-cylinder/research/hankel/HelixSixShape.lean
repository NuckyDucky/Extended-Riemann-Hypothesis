import HelixFourHits

/-! Three steps are forced at capacity with four visits. -/
noncomputable section
namespace FieldTarget.CylinderThesis.Ellipse.Corners.Census
open Finset ArithmeticFunction
variable {N d m t : ℕ}


theorem binary_size (e : Fin d → ℕ) (he : ∀ i, e i ≤ 1) :
    (∏ i, (1 + e i)) = 2^(switched e).card := by
  have h : (∏ i, (1 + e i)) = ∏ i, if e i = 1 then 2 else 1 := by
    apply prod_congr rfl
    intro i _
    have := he i
    split <;> omega
  rw [h,← prod_filter,prod_const]
  rfl

/-- Any visit making exactly three binary steps gives every axis zero
or four divisor choices. -/
theorem width_three {e : Fin d → ℕ} (he : ∀ i, e i ≤ 1)
    (hs : (switched e).card = 3) (i : Fin d) :
    axisChoices i e = 0 ∨ axisChoices i e = 4 := by
  have h := binary_size e he
  rw [hs,← mul_prod_erase _ _ (mem_univ i)] at h
  unfold axisChoices
  have := he i
  rcases (show e i = 0 ∨ e i = 1 by omega) with hi|hi <;> rw [hi] at h ⊢ <;> omega

variable {ps : List ℕ} {p : Fin 4 → Fin ps.length → ℕ}

/-- At four visits on six independent axes, all successful schedules
have exactly three ones per row after reducing modulo three. -/
theorem six_shape (hi : independent ps) (hd : ps.length = 6)
    (hp : separates ps 6 p) (l : Fin 4) :
    (∀ i, p l i % 3 ≤ 1) ∧ (switched (fun i => p l i % 3)).card = 3 := by
  have hw := visitSet_witnesses ((must_cover hi (by decide) hp).coversThin
    (by decide) (by decide +kernel) (by decide +kernel))
  have hcap : ((4:ℕ)-1).choose ((4-1)/2) = 3 := by decide
  have bits := forced_bits hw (by omega)
  constructor
  · intro i
    rw [bits]
    unfold binaryPlan
    split <;> decide
  · rw [show (fun i => p l i % 3) = binaryPlan (visitSet p) l from funext (bits l)]
    obtain ⟨h₁,h₂⟩ := row_bounds hw l
    omega

/-- Whenever all entries of this row are binary, the two lone traces
agree there for every choice of their distinguished axis. -/
theorem six_binary_row (hi : independent ps) (hd : ps.length = 6) (hp : separates ps 6 p)
    (l : Fin 4) (hl : ∀ j, p l j ≤ 1) (i : Fin ps.length) :
    axisChoices i (p l) = 0 ∨ axisChoices i (p l) = 4 := by
  have h := (six_shape hi hd hp l).2
  rw [show (fun j => p l j % 3) = p l from funext fun j => Nat.mod_eq_of_lt (by have := hl j; omega)] at h
  exact width_three hl h i

#print axioms binary_size
#print axioms width_three
#print axioms six_shape
#print axioms six_binary_row
end FieldTarget.CylinderThesis.Ellipse.Corners.Census
