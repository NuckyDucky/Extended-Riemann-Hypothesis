import DedekindDiscriminant23Field
import Mathlib.Data.Fintype.Perm
import Mathlib.GroupTheory.Perm.Sign

/-!
The standard character of the three-root permutation action is the number of fixed roots
minus one. This file checks its power identities on the actual Galois group of the
discriminant-`-23` splitting field. The series identity is local in the Euler variable.
-/

namespace FieldTarget

open scoped BigOperators

private abbrev S3 := Equiv.Perm (Fin 3)

/-- The permutation character on three letters after removing the invariant line. -/
def s3StandardTrace (g : Equiv.Perm (Fin 3)) : ℤ :=
  ((Finset.univ.filter (fun i : Fin 3 ↦ g i = i)).card : ℤ) - 1

private def permSign (g : S3) : ℤ :=
  (Equiv.Perm.sign g : ℤˣ)

private theorem s3_power_checks :
    ∀ g : S3,
      s3StandardTrace (g ^ 2) = s3StandardTrace g + 1 - permSign g ∧
      s3StandardTrace (g ^ 3) = 1 + permSign g ∧
      s3StandardTrace (g ^ 6) = 2 ∧
      g ^ 6 = 1 ∧
      s3StandardTrace (g ^ 5) = s3StandardTrace g ∧
      s3StandardTrace g =
        (3 : ℤ) * (if g = 1 then 1 else 0) - (if permSign g = 1 then 1 else 0) := by
  decide +kernel

private theorem coprime_six_remainders {j : ℕ} (hj : j.Coprime 6) :
    j % 6 = 1 ∨ j % 6 = 5 := by
  have hm : (j % 6).Coprime 6 := by
    change Nat.gcd (j % 6) 6 = 1
    rw [← Nat.gcd_rec 6 j]
    exact hj.symm
  have hsmall := Nat.mod_lt j (by decide : 0 < 6)
  interval_cases hjr : j % 6 <;> simp_all [Nat.Coprime]

private theorem s3_trace_pow_coprime_six (g : S3) {j : ℕ} (hj : j.Coprime 6) :
    s3StandardTrace (g ^ j) = s3StandardTrace g := by
  have facts := s3_power_checks g
  rw [pow_eq_pow_mod j facts.2.2.2.1]
  rcases coprime_six_remainders hj with h | h
  · rw [h, pow_one]
  · rw [h, facts.2.2.2.2.1]

/-- The checked Galois-group identification chooses an ordering of the three roots. -/
noncomputable def discriminant23GaloisPermutation :
    (Discriminant23GaloisField ≃ₐ[ℚ] Discriminant23GaloisField) ≃* Equiv.Perm (Fin 3) :=
  Classical.choice discriminant23_galois_group

/-- The standard trace on the actual Galois group of the sextic field. -/
noncomputable def discriminant23StandardTrace
    (g : Discriminant23GaloisField ≃ₐ[ℚ] Discriminant23GaloisField) : ℤ :=
  s3StandardTrace (discriminant23GaloisPermutation g)

/-- The parity of the actual Galois action on the cubic roots. -/
noncomputable def discriminant23PermutationSign
    (g : Discriminant23GaloisField ≃ₐ[ℚ] Discriminant23GaloisField) : ℤ :=
  permSign (discriminant23GaloisPermutation g)

/-- Adams identities for the standard trace at powers two, three and six. -/
theorem discriminant23_standardTrace_adams
    (g : Discriminant23GaloisField ≃ₐ[ℚ] Discriminant23GaloisField) :
    discriminant23StandardTrace (g ^ 2) =
      discriminant23StandardTrace g + 1 - discriminant23PermutationSign g ∧
    discriminant23StandardTrace (g ^ 3) = 1 + discriminant23PermutationSign g ∧
    discriminant23StandardTrace (g ^ 6) = 2 := by
  have h := s3_power_checks (discriminant23GaloisPermutation g)
  simpa only [discriminant23StandardTrace, discriminant23PermutationSign, map_pow]
    using And.intro h.1 (And.intro h.2.1 h.2.2.1)

theorem discriminant23_standardTrace_pow_coprime_six
    (g : Discriminant23GaloisField ≃ₐ[ℚ] Discriminant23GaloisField)
    {j : ℕ} (hj : j.Coprime 6) :
    discriminant23StandardTrace (g ^ j) = discriminant23StandardTrace g := by
  simpa only [discriminant23StandardTrace, map_pow]
    using s3_trace_pow_coprime_six (discriminant23GaloisPermutation g) hj

open scoped Classical in
/-- Three times the identity indicator minus the even-permutation indicator. -/
theorem discriminant23_standardTrace_eq_indicators
    (g : Discriminant23GaloisField ≃ₐ[ℚ] Discriminant23GaloisField) :
    discriminant23StandardTrace g =
      (3 : ℤ) * (if g = 1 then 1 else 0) -
        (if discriminant23PermutationSign g = 1 then 1 else 0) := by
  classical
  have h := (s3_power_checks (discriminant23GaloisPermutation g)).2.2.2.2.2
  have hOne : discriminant23GaloisPermutation g = 1 ↔ g = 1 := by
    rw [← map_one discriminant23GaloisPermutation]
    exact discriminant23GaloisPermutation.injective.eq_iff
  by_cases he : g = 1 <;> by_cases hs : permSign (discriminant23GaloisPermutation g) = 1 <;>
    simpa [discriminant23StandardTrace, discriminant23PermutationSign, hOne, he, hs] using h

/-- The degree-`j` logarithmic Euler term for a given Galois element.
At `j = 0` the totalized division gives zero. -/
noncomputable def discriminant23EulerLogTerm
    (g : Discriminant23GaloisField ≃ₐ[ℚ] Discriminant23GaloisField)
    (x : ℂ) (j : ℕ) : ℂ :=
  (discriminant23StandardTrace (g ^ j) : ℂ) * x ^ j / (j : ℂ)

theorem discriminant23_eulerLogTerm_scaled
    (g : Discriminant23GaloisField ≃ₐ[ℚ] Discriminant23GaloisField)
    (x : ℂ) (d j : ℕ) :
    discriminant23EulerLogTerm g x (d * j) =
      discriminant23EulerLogTerm (g ^ d) (x ^ d) j / (d : ℂ) := by
  simp only [discriminant23EulerLogTerm, pow_mul, Nat.cast_mul]
  ring

/-- Removing the terms divisible by two or three leaves the original trace at
each surviving exponent. The signs in this identity are inclusion-exclusion. -/
theorem discriminant23_eulerLogTerm_coprime_decomposition
    (g : Discriminant23GaloisField ≃ₐ[ℚ] Discriminant23GaloisField)
    (x : ℂ) (j : ℕ) :
    discriminant23EulerLogTerm g x j =
      (if j.Coprime 6 then (discriminant23StandardTrace g : ℂ) * x ^ j / (j : ℂ) else 0) +
      (if 2 ∣ j then discriminant23EulerLogTerm (g ^ 2) (x ^ 2) (j / 2) / 2 else 0) +
      (if 3 ∣ j then discriminant23EulerLogTerm (g ^ 3) (x ^ 3) (j / 3) / 3 else 0) -
      (if 6 ∣ j then discriminant23EulerLogTerm (g ^ 6) (x ^ 6) (j / 6) / 6 else 0) := by
  have scaled (d : ℕ) (h : d ∣ j) :
      discriminant23EulerLogTerm (g ^ d) (x ^ d) (j / d) / (d : ℂ) =
        discriminant23EulerLogTerm g x j := by
    rw [← discriminant23_eulerLogTerm_scaled, Nat.mul_div_cancel' h]
  have h2 (h : 2 ∣ j) :
      discriminant23EulerLogTerm (g ^ 2) (x ^ 2) (j / 2) / 2 =
        discriminant23EulerLogTerm g x j := by simpa only [Nat.cast_ofNat] using scaled 2 h
  have h3 (h : 3 ∣ j) :
      discriminant23EulerLogTerm (g ^ 3) (x ^ 3) (j / 3) / 3 =
        discriminant23EulerLogTerm g x j := by simpa only [Nat.cast_ofNat] using scaled 3 h
  have h6 (h : 6 ∣ j) :
      discriminant23EulerLogTerm (g ^ 6) (x ^ 6) (j / 6) / 6 =
        discriminant23EulerLogTerm g x j := by simpa only [Nat.cast_ofNat] using scaled 6 h
  have hCoprime : j.Coprime 6 ↔ ¬2 ∣ j ∧ ¬3 ∣ j := by
    have htwo : Nat.Prime 2 := by decide
    have hthree : Nat.Prime 3 := by decide
    rw [show (6 : ℕ) = 2 * 3 by decide, Nat.coprime_mul_iff_right]
    exact ⟨fun h ↦ ⟨htwo.coprime_iff_not_dvd.mp h.1.symm, hthree.coprime_iff_not_dvd.mp h.2.symm⟩,
      fun h ↦ ⟨(htwo.coprime_iff_not_dvd.mpr h.1).symm, (hthree.coprime_iff_not_dvd.mpr h.2).symm⟩⟩
  have hSix : 6 ∣ j ↔ 2 ∣ j ∧ 3 ∣ j := by
    exact ⟨fun h ↦ ⟨dvd_trans (by decide) h, dvd_trans (by decide) h⟩,
      fun h ↦ (show Nat.Coprime 2 3 by decide).mul_dvd_of_dvd_of_dvd h.1 h.2⟩
  by_cases h2j : 2 ∣ j <;> by_cases h3j : 3 ∣ j <;> simp [hCoprime, hSix, h2j, h3j]
  · rw [h2 h2j, h3 h3j, h6 (hSix.mpr ⟨h2j, h3j⟩)]
    ring
  · rw [h2 h2j]
  · rw [h3 h3j]
  · unfold discriminant23EulerLogTerm
    rw [discriminant23_standardTrace_pow_coprime_six g (hCoprime.mpr ⟨h2j, h3j⟩)]

private theorem sum_range_multiples (d N : ℕ) (hd : 0 < d) (f : ℕ → ℂ) :
    (∑ j ∈ Finset.range (N + 1), if d ∣ j then f (j / d) else 0) =
      ∑ j ∈ Finset.range (N / d + 1), f j := by
  rw [← Finset.sum_filter]
  symm
  refine Finset.sum_bij (fun j _ ↦ d * j) ?_ ?_ ?_ ?_
  · intro j hj
    have hbound : j ≤ N / d := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    have hmul : d * j ≤ N := by
      simpa only [Nat.mul_comm d j] using (Nat.le_div_iff_mul_le hd).mp hbound
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hmul), dvd_mul_right d j⟩
  · intro i _ j _ h
    exact Nat.eq_of_mul_eq_mul_left hd h
  · intro j hj
    obtain ⟨hj, hdvd⟩ := Finset.mem_filter.mp hj
    refine ⟨j / d, Finset.mem_range.mpr ?_, Nat.mul_div_cancel' hdvd⟩
    exact Nat.lt_succ_of_le (Nat.div_le_div_right (Nat.le_of_lt_succ (Finset.mem_range.mp hj)))
  · intro j _
    rw [Nat.mul_div_cancel_left j hd]

/-- Truncate the formal Euler logarithm at degree `N`. Each scaled reading
has its own exact cutoff, obtained by division by two, three or six. -/
theorem discriminant23_eulerLog_sum_through
    (g : Discriminant23GaloisField ≃ₐ[ℚ] Discriminant23GaloisField)
    (x : ℂ) (N : ℕ) :
    (∑ j ∈ Finset.range (N + 1), discriminant23EulerLogTerm g x j) =
      (∑ j ∈ (Finset.range (N + 1)).filter (fun j ↦ j.Coprime 6),
        (discriminant23StandardTrace g : ℂ) * x ^ j / (j : ℂ)) +
      (∑ j ∈ Finset.range (N / 2 + 1), discriminant23EulerLogTerm (g ^ 2) (x ^ 2) j) / 2 +
      (∑ j ∈ Finset.range (N / 3 + 1), discriminant23EulerLogTerm (g ^ 3) (x ^ 3) j) / 3 -
      (∑ j ∈ Finset.range (N / 6 + 1), discriminant23EulerLogTerm (g ^ 6) (x ^ 6) j) / 6 := by
  conv_lhs =>
    arg 2
    intro j
    rw [discriminant23_eulerLogTerm_coprime_decomposition]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_filter]
  rw [sum_range_multiples 2 N (by decide)
      (fun j ↦ discriminant23EulerLogTerm (g ^ 2) (x ^ 2) j / 2),
    sum_range_multiples 3 N (by decide)
      (fun j ↦ discriminant23EulerLogTerm (g ^ 3) (x ^ 3) j / 3),
    sum_range_multiples 6 N (by decide)
      (fun j ↦ discriminant23EulerLogTerm (g ^ 6) (x ^ 6) j / 6)]
  simp only [Finset.sum_div]

/-- Past its linear term the surviving series starts at degree five. -/
theorem discriminant23_coprime_six_eq_one_or_ge_five {j : ℕ} (hj : j.Coprime 6) :
    j = 1 ∨ 5 ≤ j := by
  by_cases h : 5 ≤ j
  · exact Or.inr h
  · have hlt : j < 5 := by omega
    interval_cases j <;> norm_num [Nat.Coprime] at *

#print axioms discriminant23_standardTrace_adams
#print axioms discriminant23_standardTrace_pow_coprime_six
#print axioms discriminant23_standardTrace_eq_indicators
#print axioms discriminant23_eulerLogTerm_scaled
#print axioms discriminant23_eulerLogTerm_coprime_decomposition
#print axioms discriminant23_eulerLog_sum_through
#print axioms discriminant23_coprime_six_eq_one_or_ge_five

end FieldTarget
