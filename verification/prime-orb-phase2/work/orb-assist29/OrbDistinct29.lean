import OrbSplits29

noncomputable section
open Finset FieldTarget FieldTarget.CylinderTest FieldTarget.AxisTables
open OAI.NumberTheory.Transcendence.Tensor.Diagonal.Crossing
open scoped Classical

namespace PrimeOrb.Assist.Splits

variable {w r g C : ℕ}

/-- All terms of second width v share one interval, even if their first widths differ. -/
theorem distinct_v (hw : 0 < w) (hg : 0 < g) (t : Fin r → Term w)
    (ht : ∀ j, Binary (t j)) (room : (1+3*w)*r ≤ 2^g) (fail : ¬ Separates C t) :
    2*w+1 ≤ (2*g-1) *
      ((univ.filter (fun j => w < (t j).u+(t j).v+g)).image (fun j => (t j).v)).card := by
  let S : Finset (Fin r) := univ.filter (fun j => w < (t j).u+(t j).v+g)
  let V := S.image (fun j => (t j).v)
  let band := fun v : ℕ => Ico (2*v+1-g) (2*v+g)
  have sub : range (2*w+1) ⊆ V.biUnion band := by
    intro s hs
    have h := Nat.le_of_lt_succ (mem_range.mp hs)
    obtain ⟨j,hv,hu⟩ := covers hw t ht room fail s h
    have hj : j ∈ S := mem_filter.mpr ⟨mem_univ _,by omega⟩
    have hvj : (t j).v ∈ V := mem_image.mpr ⟨j,hj,rfl⟩
    have cap := (t j).width
    refine mem_biUnion.mpr ⟨(t j).v,hvj,?_⟩
    change s ∈ Ico (2*(t j).v+1-g) (2*(t j).v+g)
    rw [mem_Ico]
    omega
  calc
    2*w+1 = (range (2*w+1)).card := (card_range _).symm
    _ ≤ (V.biUnion band).card := card_le_card sub
    _ ≤ ∑ v ∈ V, (band v).card := card_biUnion_le
    _ ≤ ∑ _v ∈ V, (2*g-1) := by
      apply sum_le_sum
      intro v _
      change (Ico (2*v+1-g) (2*v+g)).card ≤ 2*g-1
      rw [Nat.card_Ico]
      omega
    _ = (2*g-1) * V.card := by rw [sum_const, smul_eq_mul, mul_comm]

end PrimeOrb.Assist.Splits
end

#print axioms PrimeOrb.Assist.Splits.distinct_v
