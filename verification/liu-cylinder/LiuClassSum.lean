import LiuDifference
import Mathlib.GroupTheory.ClassEquation

/-! Grouping powers by conjugacy class and the signed prime bound. -/
namespace FieldTarget.LiuCancellation
open scoped Classical
noncomputable section

variable {G : Type} [Group G] [Fintype G]

def classes (G : Type) [Group G] [Fintype G] : Finset (ConjClasses G) :=
  Finset.univ.image ConjClasses.mk

def size (C : ConjClasses G) : ℕ :=
  (Finset.univ.filter (fun g : G => ConjClasses.mk g = C)).card

/-- Each class occurs once per element. -/
theorem group_by_class (r : ConjClasses G → ℂ) :
    ∑ C ∈ classes G, (size C : ℂ) * r C = ∑ g : G, r (ConjClasses.mk g) := by
  have h : ∀ g ∈ (Finset.univ : Finset G), ConjClasses.mk g ∈ classes G :=
    fun g hg => Finset.mem_image_of_mem _ hg
  simpa only [size,Finset.sum_const,nsmul_eq_mul] using
    Finset.sum_fiberwise_of_maps_to' h r

/-- The partition is applied after raising Frobenius to its j-th power. -/
theorem powered (g : G) (j : ℕ) :
    ∑ C ∈ classes G, (size C : ℂ) *
      (if ConjClasses.mk (g^j) = C then (1:ℂ) / size C else 0) = 1 := by
  let D := ConjClasses.mk (g^j)
  have hd : D ∈ classes G := Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have hp : 0 < size D :=
    Finset.card_pos.mpr ⟨g^j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩⟩
  rw [Finset.sum_eq_single_of_mem D hd]
  · rw [ite_eq_left (show ConjClasses.mk (g^j) = D from rfl),mul_one_div,
        div_self (by exact_mod_cast hp.ne' : (size D : ℂ) ≠ 0)]
  · intro C _ hne
    rw [ite_eq_right (Ne.symm hne),mul_zero]

def Bound : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L], LiuDifference.Bound L

theorem iff_prime : Bound ↔ LiuPrime.Bound := by
  constructor
  · intro h L _ _ _
    exact (LiuDifference.iff_test L).mp (h L)
  · intro h L _ _ _
    exact (LiuDifference.iff_test L).mpr (h L)

end
end FieldTarget.LiuCancellation

#print axioms FieldTarget.LiuCancellation.powered
#print axioms FieldTarget.LiuCancellation.iff_prime
