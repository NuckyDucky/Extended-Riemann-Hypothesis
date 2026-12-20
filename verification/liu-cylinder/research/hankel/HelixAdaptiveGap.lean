import HelixSliceCount

/-! Fixed schedules on the triple helix and the savings from an adaptive return. -/
noncomputable section
namespace FieldTarget.CylinderThesis.Ellipse.Corners.Census
open Finset ArithmeticFunction
variable {N d m t : ℕ}


def fourPhases : Fin 4 → Fin 3 → ℕ :=
  ![![0,0,0], ![1,0,0], ![0,1,0], ![0,0,1]]

def fivePhases : Fin 5 → Fin 3 → ℕ :=
  ![![0,0,0], ![0,1,1], ![1,0,1], ![1,1,0], ![2,2,2]]

def sparseZero (a b c : Fin 3) : Prop :=
  (a ≠ 0 ∨ b ≠ 0) ∧ (a ≠ 0 ∨ c ≠ 0) ∧ (b ≠ 0 ∨ c ≠ 0)

instance (a b c : Fin 3) : Decidable (sparseZero a b c) := by
  unfold sparseZero
  infer_instance

/-- With a single factor of three, at most one axis can start in digit zero. -/
theorem sparse_of_weight {x : Fin 3 → ℕ} (h : ¬9 ∣ weight x) :
    sparseZero (digit (x 0)) (digit (x 1)) (digit (x 2)) := by
  have div (n : ℕ) (hn : digit n = 0) : 3 ∣ n := by
    exact Nat.dvd_iff_mod_eq_zero.mpr (congrArg Fin.val hn)
  have aux (a b c : ℕ) (he : a*b*c = weight x) : digit a ≠ 0 ∨ digit b ≠ 0 := by
    by_contra! hz
    apply h
    rw [← he]
    exact dvd_mul_of_dvd_left (Nat.mul_dvd_mul (div _ hz.1) (div _ hz.2)) c
  exact ⟨aux _ _ (x 2) (three_weight x).symm,
    aux _ _ (x 1) (by rw [three_weight];ac_rfl),
    aux _ _ (x 0) (by rw [three_weight];ac_rfl)⟩

theorem four_upper (hn : ¬9 ∣ N) : covers N fourPhases := by
  have table : ∀ a b c : Fin 3, sparseZero a b c → ∃ i, hits (fourPhases i) a b c := by
    decide +kernel
  intro x hx
  obtain ⟨i,hi⟩ := table _ _ _ (sparse_of_weight (x:=x) (fun h => hn (dvd_trans h hx)))
  exact ⟨i,(hits_iff _ _).mp hi⟩

/-- This schedule of phases covers the full ternary cube. -/
theorem five_upper (N : ℕ) : covers N fivePhases := by
  have table : ∀ a b c : Fin 3, ∃ i, hits (fivePhases i) a b c := by
    decide +kernel
  intro x _
  obtain ⟨i,hi⟩ := table (digit (x 0)) (digit (x 1)) (digit (x 2))
  exact ⟨i,(hits_iff _ _).mp hi⟩

variable {ps : List ℕ} {ι : Type*} [Fintype ι]

/-- At true height 660 four preselected scalar visits are necessary and sufficient. -/
theorem exactly_four (hi : independent ps) (hd : ps.length = 3) :
    (∃ q : Fin 4 → Fin ps.length → ℕ, separates ps 330 q) ∧
    (∀ q : ι → Fin ps.length → ℕ, separates ps 330 q → 4 ≤ Fintype.card ι) := by
  constructor
  · rw [schedule_iff hi (by decide : 0 < 330),hd]
    exact ⟨fourPhases,four_upper (by decide)⟩
  · intro q h
    have hc := must_cover hi (by decide) h
    have key : ∀ p : ι → Fin ps.length → ℕ, covers 330 p → 4 ≤ Fintype.card ι := by
      rw [hd]
      exact fun _ h' => four_lower h'
    exact key q hc

/-- Five suffice on every three-axis grid, and are sharp at multiples of 1980. -/
theorem exactly_five (hi : independent ps) (hd : ps.length = 3) (hn : 0 < N) :
    (∃ q : Fin 5 → Fin ps.length → ℕ, separates ps N q) ∧
    (990 ∣ N → ∀ q : ι → Fin ps.length → ℕ, separates ps N q → 5 ≤ Fintype.card ι) := by
  constructor
  · rw [schedule_iff hi hn,hd]
    exact ⟨fivePhases,five_upper _⟩
  · intro hv q h
    have hc := must_cover hi hn h
    have key : ∀ p : ι → Fin ps.length → ℕ, covers N p → 5 ≤ Fintype.card ι := by
      rw [hd]
      exact fun _ h' => five_lower h' hv
    exact key q hc

#print axioms sparse_of_weight
#print axioms four_upper
#print axioms five_upper
#print axioms exactly_four
#print axioms exactly_five
end FieldTarget.CylinderThesis.Ellipse.Corners.Census
