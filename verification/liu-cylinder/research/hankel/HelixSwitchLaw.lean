import HelixSwitchTie

/-! Three axes are the first dimension in which reversals can outnumber
agreements. In every higher dimension the same turn decides the comparison. -/
noncomputable section
namespace FieldTarget.CylinderThesis.Ellipse.Corners.Census
open Finset ArithmeticFunction
variable {N d m t : ℕ}

theorem signed_switch_step (d : ℕ) (h3 : ¬3 ∣ m) :
    chi m * switchCount (d+1) m =
    ∑ t ∈ m.divisors, chi t * switchCount d t := by
  rw [switchCount,divisor_product,mul_sum,← Nat.sum_div_divisors m
    (fun t => chi t * switchCount d t)]
  apply sum_congr rfl
  intro t ht
  change chi m * (chi t * switchCount d (m/t)) = _
  rw [← mul_assoc,turn_complement h3 ht]

theorem switch_margin (d : ℕ) (hm : 0 < m) (h3 : ¬3 ∣ m) :
    excess d m ≤ chi m * switchCount (d+2) m := by
  induction d generalizing m with
  | zero =>
    rw [fixed_square hm h3]
    exact switch_lower hm
  | succ d ih =>
    rw [show d+1+2 = d+2+1 by omega,signed_switch_step _ h3,excess_step d hm]
    exact sum_le_sum fun t ht => ih (Nat.pos_of_mem_divisors ht)
      (fun h => h3 (dvd_trans h (Nat.mem_divisors.mp ht).1))

theorem switch_one_positive (k : ℕ) (hm : 0 < m) (h3 : ¬3 ∣ m) :
    0 < agreement 1 (3^k*m) := by
  rw [agreement_strip _ _ hm h3,← switch_eq _ hm h3,switch_one hm]
  exact lt_of_lt_of_le (floor_positive 0 hm) (excess_bound 1 hm)

theorem switch_many (hd : 3 ≤ d) (k : ℕ) (hm : 0 < m) (h3 : ¬3 ∣ m) :
    0 < chi m * agreement d (3^k*m) := by
  obtain ⟨j,rfl⟩ : ∃ j, d = j+1+2 := ⟨d-3,by omega⟩
  rw [agreement_strip _ _ hm h3,← switch_eq _ hm h3]
  exact (floor_positive j hm).trans_le ((excess_bound _ hm).trans (switch_margin _ hm h3))

theorem reversal_law {ps : List ℕ} (hi : independent ps) (hd : 3 ≤ ps.length)
    (hN : 0 < N) :
    ∃ k m : ℕ, 0 < m ∧ ¬3 ∣ m ∧ N = 3^k*m ∧
      ((pairedSet ps N (· < 0)).ncard < (pairedSet ps N (0 < ·)).ncard ↔ m%3 = 1) ∧
      ((pairedSet ps N (0 < ·)).ncard < (pairedSet ps N (· < 0)).ncard ↔ m%3 = 2) := by
  obtain ⟨k,m,h3,rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hN.ne' 3 (by decide)
  have hm : 0 < m := Nat.pos_of_mul_pos_left hN
  refine ⟨k,m,hm,h3,rfl,?_⟩
  have h := switch_many hd k hm h3
  rw [← agreement_read hi hN] at h
  have h0 := Nat.dvd_iff_mod_eq_zero.not.mp h3
  unfold chi at h
  split_ifs at h <;> simp only [one_mul,neg_mul] at h <;> omega

#print axioms switch_margin
#print axioms switch_one_positive
#print axioms switch_many
#print axioms reversal_law
end FieldTarget.CylinderThesis.Ellipse.Corners.Census
