import Discriminant23PaintedFrobenius
import Mathlib.NumberTheory.ArithmeticFunction.Moebius

/-! The quadratic character removes the multiples of three in the marked
Euler series. Möbius inversion of the remaining exponents leaves the prime
trace and a square term from the quadratic sign. -/

namespace FieldTarget

open ArithmeticFunction Finset
open IsDedekindDomain
open scoped NumberField

private abbrev S3 := Equiv.Perm (Fin 3)

private def permutationSign (g : S3) : ℤ := Equiv.Perm.sign g

private theorem trace_cube : ∀ g : S3,
    s3StandardTrace (g ^ 3) = 1 + permutationSign g := by
  decide +kernel

private theorem pow_six : ∀ g : S3, g ^ 6 = 1 := by
  decide +kernel

private theorem trace_nontriple_residue : ∀ (r : Fin 6) (g : S3), r.val % 3 ≠ 0 →
    s3StandardTrace (g ^ r.val) = s3StandardTrace g +
      (if r.val % 2 = 0 then 1 - permutationSign g else 0) := by
  decide +kernel

/-- The trace at a triple exponent is the quadratic trace at a third of
that exponent. On the other exponents only even powers of odd permutations
change the prime trace. -/
theorem s3_standardTrace_pow_quadratic (g : S3) (k : ℕ) :
    s3StandardTrace (g ^ k) =
      if 3 ∣ k then 1 + permutationSign (g ^ (k / 3)) else
        s3StandardTrace g + (if 2 ∣ k then 1 - permutationSign g else 0) := by
  by_cases h : 3 ∣ k
  · rw [ite_eq_left h, ← trace_cube, ← pow_mul, mul_comm (k / 3), Nat.mul_div_cancel' h]
  · have hPow : g ^ k = g ^ (k % 6) := by
      calc
        _ = g ^ (6 * (k / 6) + k % 6) := by rw [Nat.div_add_mod]
        _ = _ := by rw [pow_add, pow_mul, pow_six, one_pow, one_mul]
    let r : Fin 6 := ⟨k % 6, Nat.mod_lt _ (by decide)⟩
    have hr : r.val % 3 ≠ 0 := by dsimp [r]; omega
    have hEven : (r.val % 2 = 0) ↔ 2 ∣ k := by dsimp [r]; omega
    rw [ite_eq_right h, hPow, trace_nontriple_residue r g hr, if_congr hEven rfl rfl]

private theorem moebius_sum (n : ℕ) :
    (∑ d ∈ n.divisors, moebius d) = if n = 1 then 1 else 0 := by
  have h := congrArg (fun f : ArithmeticFunction ℤ ↦ f n) moebius_mul_coe_zeta
  simpa only [coe_mul_zeta_apply, one_apply] using h

private theorem even_quotient_divisors {n : ℕ} (hn : n ≠ 0) :
    ((2 * n).divisors.filter fun d ↦ 2 ∣ (2 * n) / d) = n.divisors := by
  ext d
  simp only [mem_filter, Nat.mem_divisors]
  constructor
  · rintro ⟨⟨hd, _⟩, ⟨a, ha⟩⟩
    refine ⟨⟨a, ?_⟩, hn⟩
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
    calc
      2 * n = (2 * n) / d * d := (Nat.div_mul_cancel hd).symm
      _ = 2 * (d * a) := by rw [ha]; ac_rfl
  · rintro ⟨⟨a, rfl⟩, hda⟩
    have hd : d ∣ 2 * (d * a) := ⟨2 * a, by ac_rfl⟩
    have hdpos : 0 < d := Nat.pos_of_ne_zero (fun h ↦ hda (by simp [h]))
    refine ⟨⟨hd, by omega⟩, ⟨a, ?_⟩⟩
    apply Nat.eq_of_mul_eq_mul_right hdpos
    rw [Nat.div_mul_cancel hd]
    ac_rfl

private theorem moebius_sum_even_quotient {k : ℕ} (hk : k ≠ 0) (a : ℤ) :
    (∑ d ∈ k.divisors, moebius d * (if 2 ∣ k / d then a else 0)) =
      if k = 2 then a else 0 := by
  by_cases he : 2 ∣ k
  · obtain ⟨n, rfl⟩ := he
    have hn : n ≠ 0 := fun h ↦ hk (by simp [h])
    simp_rw [mul_ite, mul_zero]
    rw [← sum_filter, even_quotient_divisors hn, ← sum_mul, moebius_sum]
    by_cases h : n = 1 <;> simp_all
  · have hne : k ≠ 2 := by omega
    rw [ite_eq_right hne]
    apply sum_eq_zero
    intro d hd
    have h : ¬ 2 ∣ k / d := fun h ↦ he (by
      rw [← Nat.div_mul_cancel (Nat.dvd_of_mem_divisors hd)]
      exact dvd_mul_of_dvd_left h d)
    rw [ite_eq_right h, mul_zero]

/-- Coefficientwise removal of higher Euler powers. The quadratic trace is
subtracted on the multiples of three before inversion. The remaining square
term is determined by the permutation sign. -/
theorem s3_moebius_trace_quadratic (g : S3) {k : ℕ} (hk : k ≠ 0) :
    (∑ d ∈ k.divisors with ¬ 3 ∣ d, moebius d *
      (s3StandardTrace (g ^ (k / d)) -
        (if 3 ∣ k / d then 1 + permutationSign (g ^ (k / d / 3)) else 0))) =
      (if k = 1 then s3StandardTrace g else 0) +
        (if k = 2 then 1 - permutationSign g else 0) := by
  by_cases h : 3 ∣ k
  · have h₁ : k ≠ 1 := by omega
    have h₂ : k ≠ 2 := by omega
    simp only [ite_eq_right h₁, ite_eq_right h₂, add_zero]
    apply sum_eq_zero
    intro d hd
    obtain ⟨hd, h₃⟩ := mem_filter.mp hd
    have hm : 3 ∣ d * (k / d) := by rwa [Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)]
    have hq := ((by decide : Nat.Prime 3).dvd_mul.mp hm).resolve_left h₃
    simp only [s3_standardTrace_pow_quadratic g (k / d), ite_eq_left hq, sub_self, mul_zero]
  · have hf : (k.divisors.filter fun d ↦ ¬ 3 ∣ d) = k.divisors := by
      exact filter_true_of_mem fun d hd ↦ fun hd₃ ↦ h (hd₃.trans (Nat.dvd_of_mem_divisors hd))
    rw [hf]
    calc
      _ = ∑ d ∈ k.divisors, (moebius d * s3StandardTrace g +
          moebius d * (if 2 ∣ k / d then 1 - permutationSign g else 0)) := by
        apply sum_congr rfl
        intro d hd
        have hq : ¬ 3 ∣ k / d := fun hq ↦ h (by
          rw [← Nat.div_mul_cancel (Nat.dvd_of_mem_divisors hd)]
          exact dvd_mul_of_dvd_left hq d)
        simp only [s3_standardTrace_pow_quadratic g (k / d), ite_eq_right hq, sub_zero, mul_add]
      _ = _ := by
        rw [sum_add_distrib, ← sum_mul, moebius_sum, moebius_sum_even_quotient hk]
        split_ifs <;> simp

local notation "F23" => (discriminant23QuadraticSubfield : Type)
local notation "L23" => Discriminant23GaloisField

/-- The same inversion applies to the actual unramified Euler coefficients
of the discriminant-23 class factor. -/
theorem discriminant23_eulerCoeff_moebius_quadratic
    (p : HeightOneSpectrum (𝓞 ℚ)) (hp : p.asIdeal.absNorm ≠ 23)
    (q : HeightOneSpectrum (𝓞 F23)) (P : HeightOneSpectrum (𝓞 L23))
    (hq : q.asIdeal.LiesOver p.asIdeal) (hP : P.asIdeal.LiesOver q.asIdeal)
    (σ : Gal(L23/ℚ)) (hσ : IsArithFrobAt (𝓞 ℚ) σ P.asIdeal) {k : ℕ} (hk : k ≠ 0) :
    let e : ℂ := discriminant23PermutationSign σ
    (∑ d ∈ k.divisors with ¬ 3 ∣ d, (moebius d : ℂ) *
      (discriminant23RationalEulerLogCoeff p (k / d) -
        (if 3 ∣ k / d then 1 + e ^ (k / d / 3) else 0))) =
      (if k = 1 then discriminant23RationalEulerLogCoeff p 1 else 0) +
        (if k = 2 then 1 - e else 0) := by
  let g := discriminant23GaloisPermutation σ
  have hSign (m : ℕ) : permutationSign (g ^ m) = permutationSign g ^ m := by
    simp [permutationSign, map_pow]
  have hEuler (m : ℕ) : discriminant23RationalEulerLogCoeff p m =
      (s3StandardTrace (g ^ m) : ℂ) := by
    rw [discriminant23_rationalEulerLogCoeff_eq_trace p hp q P hq hP σ hσ,
      discriminant23StandardTrace, map_pow]
  have h := congrArg (fun z : ℤ ↦ (z : ℂ)) (s3_moebius_trace_quadratic g hk)
  have he : permutationSign g = discriminant23PermutationSign σ := rfl
  simpa only [hSign, he, Int.cast_sum, Int.cast_mul, Int.cast_sub, Int.cast_add,
    Int.cast_pow, Int.cast_ite, Int.cast_one, Int.cast_zero, hEuler, pow_one] using h

#print axioms s3_standardTrace_pow_quadratic
#print axioms s3_moebius_trace_quadratic
#print axioms discriminant23_eulerCoeff_moebius_quadratic

end FieldTarget
