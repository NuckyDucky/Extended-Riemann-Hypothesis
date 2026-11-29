import S3PrimePowerHarvest

/-! The standard trace distinguishes identities from three-cycles. A quotient
in which a transposition becomes central erases that distinction. -/

namespace FieldTarget

open scoped BigOperators

private abbrev S3 := Equiv.Perm (Fin 3)
private def leftSwap : S3 := Equiv.swap 0 1
private def rightSwap : S3 := Equiv.swap 1 2
private def threeCycle : S3 := leftSwap * rightSwap

private theorem threeCycle_cube : threeCycle ^ 3 = 1 := by decide +kernel

private theorem even_cases : ∀ g : S3,
    Equiv.Perm.sign g = 1 → g = 1 ∨ g = threeCycle ∨ g = threeCycle ^ 2 := by
  decide +kernel

private theorem odd_trace_zero : ∀ g : S3,
    Equiv.Perm.sign g ≠ 1 → s3StandardTrace g = 0 := by
  decide +kernel

private theorem even_indicator_sum :
    (∑ g : S3, if Equiv.Perm.sign g = 1 then (1 : ℕ) else 0) = 3 := by
  decide +kernel

theorem s3_standardTrace_sum_zero : (∑ g : S3, s3StandardTrace g) = 0 := by
  decide +kernel

/-- Centrality of just the indicated transposition in the image kills
every even permutation. -/
theorem s3_central_quotient_eq_one_of_even {G : Type*} [Group G]
    (φ : S3 →* G)
    (hCentral : ∀ g : S3, Commute (φ (Equiv.swap 0 1)) (φ g))
    (g : S3) (hg : Equiv.Perm.sign g = 1) : φ g = 1 := by
  have hL : (φ leftSwap) ^ 2 = 1 := by
    rw [← map_pow, (by decide +kernel : leftSwap ^ 2 = 1), map_one]
  have hR : (φ rightSwap) ^ 2 = 1 := by
    rw [← map_pow, (by decide +kernel : rightSwap ^ 2 = 1), map_one]
  have hComm : Commute (φ leftSwap) (φ rightSwap) := hCentral rightSwap
  have hSquare : (φ threeCycle) ^ 2 = 1 := by
    rw [threeCycle, map_mul, hComm.mul_pow, hL, hR, mul_one]
  have hCube : (φ threeCycle) ^ 3 = 1 := by rw [← map_pow, threeCycle_cube, map_one]
  have hc : φ threeCycle = 1 := by
    rw [pow_succ, hSquare, one_mul] at hCube
    exact hCube
  rcases even_cases g hg with h | h | h
  · rw [h, map_one]
  · exact h ▸ hc
  · rw [h, map_pow, hc, one_pow]

/-- On the six group elements a majorant using only the central quotient
has mean at least one for the trace, and at least one half for its negative. -/
theorem s3_central_quotient_majorant_sum_lower {G : Type*} [Group G]
    (φ : S3 →* G)
    (hCentral : ∀ g : S3, Commute (φ (Equiv.swap 0 1)) (φ g))
    (positive : Bool) (M : G → ℝ)
    (hM : ∀ g : S3,
      (if positive then (s3StandardTrace g : ℝ) else -(s3StandardTrace g : ℝ)) ≤ M (φ g)) :
    (if positive then (6 : ℝ) else 3) ≤ ∑ g : S3, M (φ g) := by
  let d : ℝ := if positive then 2 else 1
  have hd : d ≤ M 1 := by
    cases positive
    · have h := hM threeCycle
      rw [s3_central_quotient_eq_one_of_even φ hCentral threeCycle (by decide +kernel),
        (by decide +kernel : s3StandardTrace threeCycle = -1)] at h
      simpa [d] using h
    · have h := hM 1
      rw [map_one, (by decide +kernel : s3StandardTrace (1 : S3) = 2)] at h
      simpa [d] using h
  have hPoint (g : S3) : (if Equiv.Perm.sign g = 1 then d else 0) ≤ M (φ g) := by
    by_cases h : Equiv.Perm.sign g = 1
    · rw [ite_eq_left h, s3_central_quotient_eq_one_of_even φ hCentral g h]
      exact hd
    · simpa [h, odd_trace_zero g h] using hM g
  have hCount : (∑ g : S3, if Equiv.Perm.sign g = 1 then (1 : ℝ) else 0) = 3 := by
    exact_mod_cast even_indicator_sum
  calc
    _ = d * 3 := by cases positive <;> norm_num [d]
    _ = ∑ g : S3, (if Equiv.Perm.sign g = 1 then d else 0) := by
      rw [← hCount, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro g _
      split_ifs <;> ring
    _ ≤ _ := Finset.sum_le_sum fun g _ => hPoint g

#print axioms s3_standardTrace_sum_zero
#print axioms s3_central_quotient_eq_one_of_even
#print axioms s3_central_quotient_majorant_sum_lower

end FieldTarget
