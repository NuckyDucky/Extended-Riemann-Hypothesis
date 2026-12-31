import Mathlib.Data.Complex.Basic
import Mathlib.Tactic

/-!
Threshold calculations in Sections 21, 27 and 29 of the continuous edition.
P is an arbitrary set of poles. No analyticity or zero-free region is assumed
in these computations. In particular the edge of the strip is open.
-/
noncomputable section
namespace PrimeOrb.Continuous

def edge (J θ : ℝ) := 1 - θ / (2*J+98)
def edge₀ (J : ℝ) := edge J (J-1)
def strip (P : Set ℂ) (β : ℝ) := ∀ z ∈ P, z.re < 1 → z.re ≤ β

theorem strip_iff (P : Set ℂ) (β : ℝ) :
    strip P β ↔ ¬ ∃ z ∈ P, β < z.re ∧ z.re < 1 := by
  constructor
  · rintro h ⟨z,hz,lo,hi⟩
    exact (not_lt.mpr (h z hz hi)) lo
  · intro h z hz hi
    exact le_of_not_gt fun lo => h ⟨z,hz,lo,hi⟩

theorem edge_original {J : ℝ} (h : 0 ≤ J) :
    edge₀ J = 1/2 + 50/(2*J+98) := by
  unfold edge₀ edge
  have h' : 0 < 2*J+98 := by positivity
  field_simp
  <;> ring

theorem edge_boundary {J : ℝ} (h : 0 ≤ J) : edge J (J+49) = 1/2 := by
  unfold edge
  have h' : 0 < 2*J+98 := by positivity
  field_simp
  <;> ring

theorem earlier_gap {J : ℝ} (h : 1 < J) :
    1/2 + 51/(2*J+100) - edge₀ J =
        (2*J-2)/((2*J+100)*(2*J+98)) ∧
    edge₀ J < 1/2 + 51/(2*J+100) := by
  have hJ : 0 ≤ J := by linarith
  rw [edge_original hJ]
  have h₁ : 0 < 2*J+98 := by positivity
  have h₂ : 0 < 2*J+100 := by positivity
  have eq : 1/2 + 51/(2*J+100) - (1/2 + 50/(2*J+98)) =
      (2*J-2)/((2*J+100)*(2*J+98)) := by field_simp; ring
  refine ⟨eq,sub_pos.mp ?_⟩
  rw [eq]
  exact div_pos (by linarith) (by positivity)

/-- The auxiliary exponent need only range over an unbounded set. -/
theorem cofinal_edges (P : Set ℂ) (E : Set ℕ)
    (h : ∀ N : ℕ, ∃ J ∈ E, N ≤ J) :
    (∀ J ∈ E, strip P (edge₀ J)) ↔ strip P (1/2) := by
  constructor
  · intro all z hz hi
    by_contra! big
    have hp : 0 < z.re - 1/2 := by linarith
    obtain ⟨N,hN⟩ := exists_nat_gt (50/(z.re - 1/2))
    obtain ⟨J,hE,hJ⟩ := h N
    have hNJ : (N:ℝ) ≤ (J:ℝ) := by exact_mod_cast hJ
    have hsmall : 50 / (2*(J:ℝ)+98) < z.re - 1/2 := by
      apply (div_lt_iff₀ (by positivity : (0:ℝ)<2*(J:ℝ)+98)).2
      rw [mul_comm]
      apply (div_lt_iff₀ hp).1
      linarith [Nat.cast_nonneg (α := ℝ) J]
    have lim := all J hE z hz hi
    rw [edge_original (Nat.cast_nonneg J)] at lim
    linarith
  · intro half J _ z hz hi
    rw [edge_original (Nat.cast_nonneg J)]
    exact (half z hz hi).trans (le_add_of_nonneg_right (by positivity))

/-- The precise single-exponent threshold in (jumpJ), including equality. -/
theorem jump_iff {J J' α : ℝ} (hj : 0 ≤ J) (hj' : 0 ≤ J') (ha : α < 49) :
    edge₀ J' ≤ edge J (J+α) ↔ (50*J+49*(1+α))/(49-α) ≤ J' := by
  unfold edge₀ edge
  have x : 0 < 2*J+98 := by positivity
  have y : 0 < 2*J'+98 := by positivity
  rw [sub_le_sub_iff_left, div_le_div_iff₀ x y, div_le_iff₀ (by linarith : 0 < 49-α)]
  constructor <;> intro h <;> linarith

theorem transfer_edge {P : Set ℂ} {J J' α : ℝ}
    (hj : 0 ≤ J) (hj' : 0 ≤ J') (ha : α < 49)
    (bound : (50*J+49*(1+α))/(49-α) ≤ J')
    (src : strip P (edge₀ J')) : strip P (edge J (J+α)) := by
  intro z hz hi
  exact (src z hz hi).trans ((jump_iff hj hj' ha).2 bound)

/-- For the first fixed-width interval the term ρ pays for equality at the limit. -/
theorem first_edge {J J' ρ : ℝ} (hj' : 0 ≤ J') (hr : 0 < ρ) :
    J+49 < (2*J+98+ρ)*(1-edge₀ J') ↔ 50*(2*J+98+ρ)/ρ-49 < J' := by
  have y : 0 < 2*J'+98 := by positivity
  unfold edge₀ edge
  rw [sub_sub_cancel, ← mul_div_assoc, lt_div_iff₀ y, sub_lt_iff_lt_add, div_lt_iff₀ hr]
  constructor <;> intro h <;> linarith

theorem finite_gain {J J' : ℝ} (hp : 0 ≤ J') :
    (2*J+98)*((J'-1)/(2*J'+98))-(J-1) = 50*(J'-J)/(J'+49) := by
  have x : 0 < J'+49 := by positivity
  have y : 0 < 2*J'+98 := by positivity
  field_simp
  <;> ring

theorem choose_jump {J J' s t : ℝ} (hp : 0 ≤ J') (h : s+t/2 < 50) :
    s+t/2 < (2*J+98)*((J'-1)/(2*J'+98))-(J-1) ↔
    (50*J+49*(s+t/2))/(50-s-t/2) < J' := by
  rw [finite_gain hp,lt_div_iff₀ (show 0 < J'+49 by positivity),
    div_lt_iff₀ (by linarith : 0 < 50-s-t/2)]
  constructor <;> intro u <;> linarith

theorem four_thresholds :
    (edge₀ 100000 ≤ edge 100000 (100000-1)) ∧
    (edge₀ 102042 ≤ edge 100000 100000) ∧
    (edge₀ 104169 ≤ edge 100000 100001) ∧
    (edge₀ 5002401 ≤ edge 100000 100048) ∧
    (2:ℝ) < (2*100000+98)*((104169-1)/(2*104169+98))-(100000-1) := by
  norm_num [edge₀,edge]

end PrimeOrb.Continuous
#print axioms PrimeOrb.Continuous.strip_iff
#print axioms PrimeOrb.Continuous.edge_original
#print axioms PrimeOrb.Continuous.edge_boundary
#print axioms PrimeOrb.Continuous.earlier_gap
#print axioms PrimeOrb.Continuous.cofinal_edges
#print axioms PrimeOrb.Continuous.jump_iff
#print axioms PrimeOrb.Continuous.transfer_edge
#print axioms PrimeOrb.Continuous.first_edge
#print axioms PrimeOrb.Continuous.finite_gain
#print axioms PrimeOrb.Continuous.choose_jump
#print axioms PrimeOrb.Continuous.four_thresholds
