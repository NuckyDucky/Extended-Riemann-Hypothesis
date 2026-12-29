import Mathlib

/-! Integer lifts and their real span, after PrimeOrbNear29 and OrbBoundedSpan. -/
noncomputable section
namespace PrimeOrb.IntegerWalk
open Finset
variable {I J : Type} [Fintype J]
def lift (X : I → ℤ) := fun i => (X i : ℝ)

def Near (W : J → I → ℤ) (m : ℕ) : Submodule ℝ (I → ℝ) :=
  Submodule.span ℝ {v | ∃ Y : I → ℤ, ∃ c : J → ℝ, lift Y = v ∧
    ∀ i, |(Y i:ℝ) - ∑ j, c j * W j i| ≤ 3 / m}

end PrimeOrb.IntegerWalk
namespace PrimeOrb.Paper
open Finset IntegerWalk
open scoped Classical

variable {I J : Type} [Fintype J]

def boundedNear (W : J → I → ℤ) (m : ℕ) : Submodule ℝ (I → ℝ) :=
  Submodule.span ℝ {v | ∃ Y : I → ℤ, ∃ c : J → ℝ, lift Y = v ∧
    (∀ j, |c j| ≤ 1) ∧ ∀ i, |(Y i : ℝ) - ∑ j, c j * W j i| ≤ 3 / m}

theorem column_mem (W : J → I → ℤ) (m : ℕ) (j : J) :
    lift (W j) ∈ boundedNear W m := by
  refine Submodule.subset_span ⟨W j, fun k => if k = j then 1 else 0, rfl, ?_, ?_⟩
  · intro k
    by_cases h : k = j <;> simp [h]
  · intro i
    simp [ite_mul]
    positivity

/-- Equality is at a fixed scale. The generating sets can differ.
The floor reduction is used on a single generator, never on a balanced walk. -/
theorem bounded_eq (W : J → I → ℤ) (m : ℕ) : boundedNear W m = Near W m := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro v ⟨Y,c,eq,_,he⟩
    exact Submodule.subset_span ⟨Y,c,eq,he⟩
  · apply Submodule.span_le.mpr
    rintro _ ⟨Y,c,rfl,he⟩
    let Z : I → ℤ := fun i => ∑ j, ⌊c j⌋ * W j i
    have hz (i : I) : (Z i : ℝ) = ∑ j, (⌊c j⌋ : ℝ) * (W j i : ℝ) := by
      simp [Z]
    have hcol : lift Z ∈ boundedNear W m := by
      have eq : lift Z = ∑ j, (⌊c j⌋ : ℝ) • lift (W j) := by
        ext i
        rw [Finset.sum_apply]
        simp only [Pi.smul_apply, smul_eq_mul, lift]
        exact hz i
      rw [eq]
      exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (column_mem W m j)
    have hrem : lift (Y - Z) ∈ boundedNear W m := by
      refine Submodule.subset_span ⟨Y - Z, fun j => Int.fract (c j), rfl, ?_, ?_⟩
      · intro j
        rw [abs_of_nonneg (Int.fract_nonneg _)]
        exact (Int.fract_lt_one _).le
      · intro i
        simp only [Pi.sub_apply, Int.cast_sub, hz, Int.fract, sub_mul, sum_sub_distrib]
        convert he i using 2
        ring
    have e : lift (Y - Z) + lift Z = lift Y := by
      ext i
      simp [lift]
    rw [← e]
    exact Submodule.add_mem _ hrem hcol

end PrimeOrb.Paper
end
#print axioms PrimeOrb.Paper.column_mem
#print axioms PrimeOrb.Paper.bounded_eq
