import Mathlib

/-! A vector-space form of the eight-corner defect in Helminen (2612.10132v1, §7).
All the lengths here are dimensions. No synthetic section object is assumed. -/
noncomputable section
namespace PrimeOrb.Corners
open Module
variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V] [FiniteDimensional k V]
  (X Y Z : Submodule k V)

def alt : ℤ :=
  (finrank k V : ℤ) - finrank k X - finrank k Y - finrank k Z +
    finrank k ↥(X ⊓ Y) + finrank k ↥(X ⊓ Z) + finrank k ↥(Y ⊓ Z) -
    finrank k ↥(X ⊓ Y ⊓ Z)

def joint : ℕ := finrank k (V ⧸ (X ⊔ Y ⊔ Z))

def defect : ℕ :=
  finrank k ↥((X ⊔ Y) ⊓ Z) - finrank k ↥((X ⊓ Z) ⊔ (Y ⊓ Z))

omit [FiniteDimensional k V] in
theorem contained : (X ⊓ Z) ⊔ (Y ⊓ Z) ≤ (X ⊔ Y) ⊓ Z :=
  sup_le (inf_le_inf_right _ le_sup_left) (inf_le_inf_right _ le_sup_right)

omit [FiniteDimensional k V] in
theorem meet : (X ⊓ Z) ⊓ (Y ⊓ Z) = X ⊓ Y ⊓ Z := by
  ext v
  simp only [Submodule.mem_inf]
  tauto

theorem missing : defect X Y Z = 0 ↔ (X ⊓ Z) ⊔ (Y ⊓ Z) = (X ⊔ Y) ⊓ Z := by
  rw [defect,Nat.sub_eq_zero_iff_le]
  exact ⟨Submodule.eq_of_le_of_finrank_le (contained X Y Z),fun e => le_of_eq
    (congrArg (fun U : Submodule k V => finrank k U) e.symm)⟩

theorem eight : alt X Y Z = (joint X Y Z : ℤ) - defect X Y Z := by
  have a := Submodule.finrank_sup_add_finrank_inf_eq X Y
  have b := Submodule.finrank_sup_add_finrank_inf_eq (X ⊔ Y) Z
  have c := Submodule.finrank_sup_add_finrank_inf_eq (X ⊓ Z) (Y ⊓ Z)
  rw [meet] at c
  have d := (X ⊔ Y ⊔ Z).finrank_quotient_add_finrank
  have e := Submodule.finrank_mono (contained X Y Z)
  unfold alt joint defect
  omega

theorem upper : alt X Y Z ≤ joint X Y Z := by
  rw [eight]
  omega

theorem equality : alt X Y Z = joint X Y Z ↔ (X ⊓ Z) ⊔ (Y ⊓ Z) = (X ⊔ Y) ⊓ Z := by
  rw [eight,← missing]
  omega

#print axioms missing
#print axioms eight
#print axioms equality
end PrimeOrb.Corners
