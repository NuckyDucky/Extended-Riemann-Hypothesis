import OrbOnes29
import PrimeOrbSharedRows29

noncomputable section
namespace PrimeOrb.Assist.Ones

open Finset FieldTarget FieldTarget.CylinderTest
open OAI.NumberTheory.Transcendence.Tensor.Diagonal.Crossing
open PrimeOrb.PrivateTest PrimeOrb.PrivateResidue
open scoped Classical

variable {w : ℕ}

theorem nonzero_read (j : Fin (w+1)) (z : Quad w) : read (family w j) z ≠ 0 := by
  apply ne_of_gt
  unfold CylinderTest.read Term.contract
  have pos (k : ℕ) : (univ : Finset (Label k)).Nonempty :=
    ⟨⟨0, by positivity⟩, mem_univ _⟩
  refine Finset.sum_pos (fun i _ => ?_) (pos _)
  refine Finset.sum_pos (fun l _ => ?_) (pos _)
  refine Finset.sum_pos (fun a _ => ?_) (pos _)
  refine Finset.sum_pos (fun b _ => ?_) (pos _)
  change (0 : ℤ) < 1 * 1 * 1 * 1
  norm_num

private theorem other (hw : 0 < w) (j : Fin (w+1)) : ∃ l : Fin (w+1), l ≠ j := by
  by_cases h : j.val = 0
  · exact ⟨⟨1, by omega⟩, fun e => by have := congrArg Fin.val e; simp [h] at this⟩
  · exact ⟨⟨0, by omega⟩, fun e => h (congrArg Fin.val e.symm)⟩

theorem no_private (hw : 0 < w) (j : Fin (w+1)) :
    privateRows (family w) j = ∅ := by
  obtain ⟨l,hl⟩ := other hw j
  apply eq_empty_of_forall_notMem
  intro z hz
  exact nonzero_read l z ((mem_filter.mp hz).2.2.2 l hl)

theorem all_shared (hw : 0 < w) (j : Fin (w+1)) :
    shared (family w) j = univ.filter (fun z : Quad w => target z = 0) := by
  obtain ⟨l,hl⟩ := other hw j
  ext z
  simp only [shared, mem_filter, mem_univ, true_and]
  exact ⟨fun h => h.1, fun h => ⟨h,nonzero_read j z,l,hl,nonzero_read l z⟩⟩

theorem modulus_zero (hw : 0 < w) (j : Fin (w+1)) : modulus (family w) j = 0 := by
  simp [modulus, no_private hw]

theorem weight_one (hw : 0 < w) (j : Fin (w+1)) : weight (family w) j = 1 := by
  simp [weight, scale, modulus_zero hw]

/-- Already a single column accounts for every ordered off-diagonal pair. -/
theorem full_edges (hw : 0 < w) (j : Fin (w+1)) :
    bound w + edges (family w) j = (bound w)^2 := by
  have not_allowed (x y : Pair w) :
      ¬ allowed (entries (family w j)) (modulus (family w) j) x y := by
    rw [allowed, modulus_zero hw, Nat.cast_zero, zero_dvd_iff, entries]
    split <;> exact nonzero_read j _
  have all (x : Pair w) :
      (univ.filter fun y => y ≠ x ∧
        ¬ allowed (entries (family w j)) (modulus (family w) j) y x) = univ.erase x := by
    ext y
    simp [not_allowed]
  have card : Fintype.card (Pair w) = bound w := card_pair w
  have pos : 0 < bound w := by unfold bound; positivity
  rw [edges, arcs_eq]
  simp only [all, card_erase_of_mem (mem_univ _), card_univ, card, sum_const,
    smul_eq_mul]
  rw [Nat.mul_sub, mul_one, sq, Nat.add_sub_of_le (Nat.le_mul_of_pos_right _ pos)]

theorem no_room (hw : 0 < w) : ¬ Room (family w) := by
  unfold Room
  simp only [weight_one hw, one_mul, not_lt]
  let j : Fin (w+1) := ⟨0, Nat.succ_pos _⟩
  have hc : (1 : ℝ) ≤ ∑ i, (cost (family w i) : ℝ) := by
    have h : 1 ≤ cost (family w j) := by unfold cost; exact Nat.one_le_pow _ _ (by decide)
    exact le_trans (by exact_mod_cast h : (1 : ℝ) ≤ (cost (family w j) : ℝ))
      (single_le_sum (f := fun i => (cost (family w i) : ℝ))
        (fun _ _ => Nat.cast_nonneg _) (mem_univ j))
  have he : (edges (family w) j : ℝ) ≤ ∑ i, (edges (family w) i : ℝ) :=
    single_le_sum (f := fun i => (edges (family w) i : ℝ))
      (fun _ _ => Nat.cast_nonneg _) (mem_univ j)
  have hb : (bound w : ℝ) + edges (family w) j = (bound w : ℝ)^2 := by
    exact_mod_cast full_edges hw j
  rw [← hb]
  exact le_trans (add_le_add le_rfl he) (le_mul_of_one_le_left (by positivity) hc)

#print axioms nonzero_read
#print axioms no_private
#print axioms all_shared
#print axioms modulus_zero
#print axioms weight_one
#print axioms full_edges
#print axioms no_room

end PrimeOrb.Assist.Ones
