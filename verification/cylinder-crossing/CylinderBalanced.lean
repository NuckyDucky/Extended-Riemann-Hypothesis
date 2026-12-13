import CylinderCentering

/-!
# Disjoint multisets with identical three-site marginals

Only natural counts appear in the comparison. The local tests include
every indicator on a triple of sites and the constant function one.
-/
noncomputable section
open Finset Filter
open OAI.NumberTheory.Transcendence.Tensor.Diagonal.Crossing
open scoped Classical

namespace FieldTarget.CylinderTest
open AxisTables


variable {w r C : ℕ}

def Balanced (C : ℕ) (t : Fin r → Term w) : Prop :=
  ∃ m n : Quad w → ℕ, (∀ x, m x ≤ 2^(C*w)) ∧ (∀ x, n x ≤ 2^(C*w)) ∧
    (∀ x, m x = 0 ∨ n x = 0) ∧ (∑ x, m x) = (∑ x, n x) ∧
    (∀ Y : Quad w → ℕ, Local (fun x => (Y x : ℤ)) → total m Y = total n Y) ∧
    (∀ j, total m (loops (t j)) = total n (loops (t j))) ∧
    total m matchBit ≠ total n matchBit

theorem balanced (t : Fin r → Term w) (ht : ∀ j, Ordinary (t j))
    (h : Centered C t) : Balanced C t := by
  obtain ⟨f,hf,hz,ne,cancel⟩ := h
  let m (x) := (f x).toNat
  let n (x) := (-f x).toNat
  have eq (x) : f x = (m x : ℤ) - n x := by unfold m n; omega
  have same (Y : Quad w → ℕ) (hy : Local (fun x => (Y x : ℤ))) :
      total m Y = total n Y := by
    exact (total_eq eq (Y := Y) (Z := fun x => (Y x : ℤ)) (fun _ => rfl)).mp (cancel _ hy)
  refine ⟨m,n,fun x => ?_,fun x => ?_,fun x => ?_,?_,same,
    fun j => (total_eq eq (loops_eq _ (ht j))).mp (hz j),
    fun h => ne ((total_eq eq matchBit_eq).mpr h)⟩
  · have a := abs_le.mp (hf x)
    have b : (m x : ℤ) ≤ 2^(C*w) := by unfold m; omega
    exact_mod_cast b
  · have a := abs_le.mp (hf x)
    have b : (n x : ℤ) ≤ 2^(C*w) := by unfold n; omega
    exact_mod_cast b
  · unfold m n
    omega
  · simpa [total] using same (fun _ => 1) (.inl fun _ _ _ _ => rfl)

def BalancedCounts : Prop :=
  ∃ C D : ℕ, 0 < D ∧ ∃ᶠ w : ℕ in atTop,
    ∀ (r : ℕ) (t : Fin r → Term w), r ≤ 2^(w/D) →
    (∀ j, Ordinary (t j)) → Balanced C t

theorem balanced_iff_collisions : BalancedCounts ↔ Collisions := by
  constructor
  · rintro ⟨C,D,hD,late⟩
    refine ⟨C,D,hD,late.mono ?_⟩
    intro w h r t hr ht _ _
    obtain ⟨m,n,hm,hn,_,_,_,eq,ne⟩ := h r t hr ht
    exact ⟨m,n,hm,hn,eq,ne⟩
  · intro h
    obtain ⟨C,D,hD,late⟩ := centering_iff_separation.mpr
      (counts_iff_separation.mp (collisions_iff_counts.mp h))
    exact ⟨C,D,hD,late.mono fun _ a r t hr ht => balanced t ht (a r t hr ht)⟩

theorem balanced_iff : BalancedCounts ↔ RootedPrice.Obstruction :=
  balanced_iff_collisions.trans collisions_iff

end FieldTarget.CylinderTest
end

#print axioms FieldTarget.CylinderTest.balanced
#print axioms FieldTarget.CylinderTest.balanced_iff_collisions
#print axioms FieldTarget.CylinderTest.balanced_iff
