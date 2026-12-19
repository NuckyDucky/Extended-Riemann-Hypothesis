import HelixPairEquality

/-! A one-vote margin has a different arithmetic characterization at three
axes than at any higher dimension. -/
noncomputable section
namespace FieldTarget.CylinderThesis.Ellipse.Corners.Census
open Finset ArithmeticFunction
variable {N d m t : ℕ}


theorem floor_at_unit (d : ℕ) : floorCount d 1 = 1 := by
  induction d with
  | zero => simp [floorCount]
  | succ d ih => simp [floorCount,ih]

theorem floor_gt_one (d : ℕ) (hm : 0 < m) (h : m ≠ 1) :
    1 < floorCount (d+2) m := by
  have h1 := Nat.one_mem_divisors.mpr hm.ne'
  have h2 : m ∈ m.divisors.erase 1 := mem_erase.mpr ⟨h,Nat.mem_divisors.mpr ⟨dvd_refl _,hm.ne'⟩⟩
  rw [floorCount,← add_sum_erase _ _ h1,floor_at_unit]
  exact lt_add_of_pos_right _ (sum_pos
    (fun _ ht => floor_positive d (Nat.pos_of_mem_divisors (mem_of_mem_erase ht))) ⟨m,h2⟩)

theorem paired_abs (d k : ℕ) (hm : 0 < m) (h3 : ¬3 ∣ m) :
    |agreement (d+1+2) (3^k*m)| = chi m * agreement (d+1+2) (3^k*m) := by
  have h := switch_many (d := d+1+2) (by omega) k hm h3
  rcases chi_unit h3 with he | he
  · rw [he,one_mul] at h ⊢
    exact abs_of_pos h
  · rw [he,neg_one_mul] at h ⊢
    exact abs_of_neg (by omega)

theorem one_vote_three (k : ℕ) (hm : 0 < m) (h3 : ¬3 ∣ m) :
    |agreement 3 (3^k*m)| = 1 ↔ thin m := by
  have h := (paired_floor 0 k hm h3).2
  rw [floor_one_axis hm] at h
  rw [paired_abs 0 k hm h3,eq_comm]
  exact h

theorem one_vote_higher (d k : ℕ) (hm : 0 < m) (h3 : ¬3 ∣ m) :
    |agreement (d+4) (3^k*m)| = 1 ↔ m = 1 := by
  rw [paired_abs (d+1) k hm h3]
  constructor
  · intro h
    by_contra hn
    exact (floor_gt_one d hm hn).not_ge ((paired_floor (d+1) k hm h3).1.trans_eq h)
  · rintro rfl
    have ht : thin 1 := fun _ hp hd => False.elim (hp.not_dvd_one hd)
    exact ((paired_floor (d+1) k hm h3).2.mpr ht).symm.trans (floor_at_unit _)

#print axioms one_vote_three
#print axioms one_vote_higher
end FieldTarget.CylinderThesis.Ellipse.Corners.Census
