import HelixBias

/-! Positive grids win at every positive half-height as soon as one axis
is present. Ordered factorizations give a uniform lower bound on the gap. -/
noncomputable section
namespace FieldTarget.CylinderThesis.Ellipse.Corners.Census
open Finset
variable {N : ℕ}

theorem base_nonneg (hN : 0 < N) : 0 ≤ excess 0 N := by
  rw [local_product hN]
  apply prod_nonneg
  intro p _
  unfold localBias
  split_ifs <;> positivity

theorem tie_iff (hN : 0 < N) :
    excess 0 N = 0 ↔ ∃ p ∈ N.primeFactors, p%3 = 2 ∧ Odd (N.factorization p) := by
  rw [local_product hN,prod_eq_zero_iff]
  apply exists_congr
  intro p
  apply and_congr_right
  intro _
  unfold localBias
  simp only [← Nat.not_even_iff_odd]
  split_ifs <;> simp_all <;> omega

/-- The ordered divisor count with one coordinate for each retained axis. -/
def floorCount : ℕ → ℕ → ℤ
  | 0,n => if n = 1 then 1 else 0
  | d+1,n => ∑ t ∈ n.divisors, floorCount d t

theorem floor_one_axis (hN : 0 < N) : floorCount 1 N = 1 := by
  rw [floorCount]
  simp [floorCount,Nat.mem_divisors,hN.ne']

theorem floor_positive (d : ℕ) (hN : 0 < N) : 0 < floorCount (d+1) N := by
  induction d generalizing N with
  | zero => rw [floor_one_axis hN];decide
  | succ d ih =>
    rw [floorCount]
    exact sum_pos (fun _ ht => ih (Nat.pos_of_mem_divisors ht))
      ⟨1,Nat.one_mem_divisors.mpr hN.ne'⟩

theorem excess_bound (d : ℕ) (hN : 0 < N) : floorCount d N ≤ excess d N := by
  induction d generalizing N with
  | zero =>
    rw [floorCount]
    split
    · subst N
      rw [excess_zero (by decide)]
      simp [chi]
    · exact base_nonneg hN
  | succ d ih =>
    rw [floorCount,excess_step d hN]
    exact sum_le_sum fun _ ht => ih (Nat.pos_of_mem_divisors ht)

theorem positive_wins {ps : List ℕ} (hi : independent ps) (hd : 0 < ps.length) (hN : 0 < N) :
    (shade ps N (· < 0)).ncard < (shade ps N (0 < ·)).ncard := by
  have h := excess_bound ps.length hN
  rw [← excess_read hi hN] at h
  have ht : 0 < floorCount ps.length N := by
    obtain ⟨d,he⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
    rw [he]
    exact floor_positive d hN
  omega

#print axioms tie_iff
#print axioms excess_bound
#print axioms positive_wins
end FieldTarget.CylinderThesis.Ellipse.Corners.Census
