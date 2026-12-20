import HelixOneVote

/-! The paired reading is nonzero on exactly the grids visible at the start.
Its population is an ordered divisor count on the reduced half-height. -/
noncomputable section
namespace FieldTarget.CylinderThesis.Ellipse.Corners.Census
open Finset ArithmeticFunction
variable {N d m t : ℕ}


theorem pairing_total (d : ℕ) (hN : 0 < N) :
    (pairedMarks d N (0 < ·)).ncard + (pairedMarks d N (· < 0)).ncard =
    (rawMarks d N (tone 1)).ncard + (rawMarks d N (tone (-1))).ncard := by
  have hfin := finite_marks d hN
  have h1 : Disjoint (pairedMarks d N (0 < ·)) (pairedMarks d N (· < 0)) :=
    Set.disjoint_left.mpr fun _ ha hb => ha.2.not_ge hb.2.le
  have h2 : Disjoint (rawMarks d N (tone 1)) (rawMarks d N (tone (-1))) := by
    apply Set.disjoint_left.mpr
    rintro r ⟨_,hp⟩ ⟨_,hn⟩
    simp [tone] at hp hn
    omega
  have he : pairedMarks d N (0 < ·) ∪ pairedMarks d N (· < 0) =
      rawMarks d N (tone 1) ∪ rawMarks d N (tone (-1)) := by
    ext r
    have hp : paired r = 0 ↔ atStart r = 0 := by
      rw [paired,mul_eq_zero]
      exact ⟨fun h => h.elim id fun hz => by simp [atStart,hz],Or.inl⟩
    simp only [Set.mem_union,pairedMarks,rawMarks,Set.mem_ofPred_eq,tone,mul_one,mul_neg_one]
    by_cases h : r ∈ marks d N <;> simp only [h,true_and,false_and]
    omega
  rw [← Set.ncard_union_eq h1 (hfin.subset fun _ h => h.1) (hfin.subset fun _ h => h.1),
      ← Set.ncard_union_eq h2 (hfin.subset fun _ h => h.1) (hfin.subset fun _ h => h.1),he]

theorem visible_count (d k : ℕ) (hm : 0 < m) (h3 : ¬3 ∣ m) :
    ((pairedMarks d (3^k*m) (0 < ·)).ncard : ℤ) +
      (pairedMarks d (3^k*m) (· < 0)).ncard = floorCount (d+2) m := by
  have hp : (1:ℤ) = 1 ∨ (1:ℤ) = -1 := Or.inl rfl
  have hn : (-1:ℤ) = 1 ∨ (-1:ℤ) = -1 := Or.inr rfl
  rw [← Nat.cast_add,pairing_total _ (by positivity),origin_sum _ (by positivity) hp,
    origin_sum _ (by positivity) hn,sign_without_three _ hm hp,sign_without_three _ hm hn,
    factorsOfSign,factorsOfSign,sum_filter,sum_filter,← sum_add_distrib,Nat.cast_sum,floorCount]
  apply sum_congr rfl
  intro t ht
  have hi : ¬3 ∣ t := fun h => h3 (dvd_trans h (Nat.mem_divisors.mp ht).1)
  rcases chi_unit hi with h|h <;> simp [h,quiet_floor _ (Nat.pos_of_mem_divisors ht)]

theorem paired_population {ps : List ℕ} (hi : independent ps)
    (k : ℕ) (hm : 0 < m) (h3 : ¬3 ∣ m) :
    ((pairedSet ps (3^k*m) (0 < ·)).ncard : ℤ) +
      (pairedSet ps (3^k*m) (· < 0)).ncard = floorCount (ps.length+2) m := by
  rw [paired_count hi (by positivity),paired_count hi (by positivity),visible_count _ k hm h3]

#print axioms pairing_total
#print axioms visible_count
#print axioms paired_population
end FieldTarget.CylinderThesis.Ellipse.Corners.Census
