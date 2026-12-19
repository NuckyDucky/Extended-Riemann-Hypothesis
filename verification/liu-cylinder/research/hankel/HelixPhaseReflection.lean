import HelixDigitCube

/-! Swap the two constrained digits in any phase design. -/
noncomputable section
namespace FieldTarget.CylinderThesis.Ellipse.Corners.Census
open Finset ArithmeticFunction
variable {N d m t : ℕ}


/-- Reflect the cube across digit 1. The phases 0 and 1 switch roles. -/
def reflectDigit (a : Fin 3) : Fin 3 := ⟨2 - a.val,by omega⟩

def reflectPhase (n : ℕ) : ℕ := (4 - n%3)%3

theorem reflect_involutive (a : Fin 3) : reflectDigit (reflectDigit a) = a := by
  fin_cases a <;> rfl

theorem reflect_missed (n : ℕ) : missed (reflectPhase n) = reflectDigit (missed n) := by
  simp only [Fin.ext_iff,missed,reflectDigit,reflectPhase]
  omega

theorem reflect_hits (e : Fin 3 → ℕ) (a b c : Fin 3) :
    hits (fun i => reflectPhase (e i)) a b c ↔
      hits e (reflectDigit a) (reflectDigit b) (reflectDigit c) := by
  have h (x y : Fin 3) : x ≠ reflectDigit y ↔ reflectDigit x ≠ y :=
    not_congr ⟨fun he => by rw [he,reflect_involutive],
      fun he => by rw [← he,reflect_involutive]⟩
  simp only [hits,reflect_missed,h]

variable {ι : Type*} {k s : ℕ} {q : ι → Fin 3 → ℕ}

def reflectPlan (q : ι → Fin 3 → ℕ) : ι → Fin 3 → ℕ := fun l i => reflectPhase (q l i)

/-- Interchange the two scarce residues in both the height and the queries. -/
theorem coversDigits.reflect (h : coversDigits k s q) : coversDigits s k (reflectPlan q) := by
  have swap : ∀ a b c : Fin 3,
      usesDigit 0 (reflectDigit a) (reflectDigit b) (reflectDigit c) = usesDigit 2 a b c ∧
      usesDigit 2 (reflectDigit a) (reflectDigit b) (reflectDigit c) = usesDigit 0 a b c := by
    decide +kernel
  intro a b c h₀ h₂
  obtain ⟨h0,h2⟩ := swap a b c
  obtain ⟨l,hl⟩ := h (reflectDigit a) (reflectDigit b) (reflectDigit c)
    (h0.trans_le h₂) (h2.trans_le h₀)
  exact ⟨l,(reflect_hits _ _ _ _).mpr hl⟩

variable [Fintype ι]

theorem reflect_slice (q : ι → Fin 3 → ℕ) :
    sliceSet (reflectPlan q) 0 = sliceSet q 2 := by
  have h : ∀ x : Fin 3, (0 ≠ reflectDigit x ↔ 2 ≠ x) := by decide
  ext i
  simp only [sliceSet,mem_filter,reflectPlan,reflect_missed,h]

#print axioms reflect_hits
#print axioms coversDigits.reflect
#print axioms reflect_slice
end FieldTarget.CylinderThesis.Ellipse.Corners.Census
