import CylinderWeilTrace
import Mathlib.NumberTheory.ArithmeticFunction.Moebius

/-! Prime-power inversion for the degree-24 cylinder in the base-minus-upper
orientation. All marks omit the common weight `log p`. -/

namespace CylinderWeilTrace

open ArithmeticFunction FieldTarget Finset

/-- The unfiltered relative mark for the sextic over its quadratic base. -/
def sexticRelativeMark (g : RootPerm) (k : ℕ) : ℤ :=
  -2 * s3StandardTrace (g ^ k)

/-- Logarithmic derivative mark of the quadratic base zeta. -/
def quadraticZetaMark (g : RootPerm) (k : ℕ) : ℤ :=
  if Equiv.Perm.sign (g ^ k) = 1 then -2 else 0

/-- Logarithmic derivative mark of the degree-eight base zeta. -/
def degreeEightZetaMark (g : RootPerm) (r : ZMod 12) (k : ℕ) : ℤ :=
  if r ^ k = 1 then 4 * quadraticZetaMark g k else 0

/-- A doubled exponent removes the mod-12 restriction. The mark is four
times the unfiltered sextic relative mark plus the quadratic correction. -/
theorem even_powerMark (g : RootPerm) (r : ZMod 12) (hr : r ^ 2 = 1) (k : ℕ) :
    powerMark g r (2 * k) =
      4 * sexticRelativeMark g k + 8 * (-2 - quadraticZetaMark g k) := by
  have h : ∀ q : RootPerm,
      -8 * s3StandardTrace (q ^ 2) =
        4 * sexticRelativeMark q 1 + 8 * (-2 - quadraticZetaMark q 1) := by
    decide +kernel
  rw [mul_comm 2 k]
  simpa only [powerMark, pow_mul, show (r ^ k) ^ 2 = 1 by
    rw [← pow_mul, mul_comm k 2, pow_mul, hr, one_pow], ite_true,
    sexticRelativeMark, quadraticZetaMark, pow_one] using h (g ^ k)

/-- A tripled exponent reads twice the degree-eight base mark. -/
theorem triple_powerMark (g : RootPerm) (r : ZMod 12) (hr : r ^ 2 = 1) (k : ℕ) :
    powerMark g r (3 * k) = 2 * degreeEightZetaMark g r k := by
  have h : ∀ q : RootPerm,
      -8 * s3StandardTrace (q ^ 3) = 8 * quadraticZetaMark q 1 := by
    decide +kernel
  have hr3 : r ^ 3 = r := by rw [pow_succ, hr, one_mul]
  rw [mul_comm 3 k]
  have hrk : (r ^ k) ^ 3 = r ^ k := by rw [← pow_mul, mul_comm k 3, pow_mul, hr3]
  by_cases hk : r ^ k = 1
  · simpa only [powerMark, pow_mul, hrk, hk, one_pow, ite_true, degreeEightZetaMark,
      quadraticZetaMark, pow_one, ← mul_assoc, show (2 : ℤ) * 4 = 8 by decide]
      using h (g ^ k)
  · simp only [powerMark, pow_mul, hrk, hk, ite_false, degreeEightZetaMark, mul_zero]

private theorem perm_pow_six : ∀ g : RootPerm, g ^ 6 = 1 := by decide +kernel

private theorem residue_pow_six (r : ZMod 12) (hr : r ^ 2 = 1) : r ^ 6 = 1 := by
  rw [show (6 : ℕ) = 2 * 3 by decide, pow_mul, hr, one_pow]

/-- A sixth exponent reads sixteen times the ordinary zeta mark. -/
theorem sixth_powerMark (g : RootPerm) (r : ZMod 12) (hr : r ^ 2 = 1) (k : ℕ) :
    powerMark g r (6 * k) = -16 := by
  simp only [powerMark, pow_mul, perm_pow_six, residue_pow_six r hr, one_pow, ite_true]
  decide +kernel

private theorem coprime_six_iff (k : ℕ) : k.Coprime 6 ↔ ¬ 2 ∣ k ∧ ¬ 3 ∣ k := by
  have h₂ : Nat.Prime 2 := by decide
  have h₃ : Nat.Prime 3 := by decide
  rw [show (6 : ℕ) = 2 * 3 by decide, Nat.coprime_mul_iff_right]
  exact and_congr
    ⟨fun h ↦ h₂.coprime_iff_not_dvd.mp h.symm, fun h ↦ (h₂.coprime_iff_not_dvd.mpr h).symm⟩
    ⟨fun h ↦ h₃.coprime_iff_not_dvd.mp h.symm, fun h ↦ (h₃.coprime_iff_not_dvd.mpr h).symm⟩

private theorem powerMark_coprime (g : RootPerm) (r : ZMod 12) (hr : r ^ 2 = 1)
    {k : ℕ} (hk : k.Coprime 6) : powerMark g r k = powerMark g r 1 := by
  have h₀ := (coprime_six_iff k).mp hk
  have hmod : k % 6 = 1 ∨ k % 6 = 5 := by omega
  unfold powerMark
  rw [pow_eq_pow_mod k (perm_pow_six g), pow_eq_pow_mod k (residue_pow_six r hr)]
  rcases hmod with h | h
  · rw [h]
  · rw [h]
    exact (show ∀ (a : RootPerm) (b : ZMod 12), b ^ 2 = 1 →
      (if b ^ 5 = 1 then -8 * s3StandardTrace (a ^ 5) else 0) =
        (if b ^ 1 = 1 then -8 * s3StandardTrace (a ^ 1) else 0) by decide +kernel) g r hr

/-- The four dilated Euler readings, written with the actual smaller-field
marks used at the square and cube scales. -/
def siftedPowerMark (g : RootPerm) (r : ZMod 12) (k : ℕ) : ℤ :=
  powerMark g r k -
    (if 2 ∣ k then 4 * sexticRelativeMark g (k / 2) +
      8 * (-2 - quadraticZetaMark g (k / 2)) else 0) -
    (if 3 ∣ k then 2 * degreeEightZetaMark g r (k / 3) else 0) +
    (if 6 ∣ k then -16 else 0)

/-- The four readings retain the original paint at every exponent coprime to
six and cancel exactly at every other exponent. -/
theorem siftedPowerMark_eq (g : RootPerm) (r : ZMod 12) (hr : r ^ 2 = 1) (k : ℕ) :
    siftedPowerMark g r k = if k.Coprime 6 then powerMark g r 1 else 0 := by
  have h₂ (h : 2 ∣ k) :
      4 * sexticRelativeMark g (k / 2) + 8 * (-2 - quadraticZetaMark g (k / 2)) =
        powerMark g r k := by
    simpa only [Nat.mul_div_cancel' h] using (even_powerMark g r hr (k / 2)).symm
  have h₃ (h : 3 ∣ k) : 2 * degreeEightZetaMark g r (k / 3) = powerMark g r k := by
    simpa only [Nat.mul_div_cancel' h] using (triple_powerMark g r hr (k / 3)).symm
  have h₆ (h : 6 ∣ k) : (-16 : ℤ) = powerMark g r k := by
    simpa only [Nat.mul_div_cancel' h] using (sixth_powerMark g r hr (k / 6)).symm
  have six_iff : 6 ∣ k ↔ 2 ∣ k ∧ 3 ∣ k := by omega
  unfold siftedPowerMark
  by_cases htwo : 2 ∣ k <;> by_cases hthree : 3 ∣ k <;>
    simp [coprime_six_iff, six_iff, htwo, hthree]
  · rw [h₂ htwo, h₃ hthree, h₆ (six_iff.mpr ⟨htwo, hthree⟩)]
    ring
  · rw [h₂ htwo, sub_self]
  · rw [h₃ hthree, sub_self]
  · exact powerMark_coprime g r hr ((coprime_six_iff k).mpr ⟨htwo, hthree⟩)

/-- Möbius inversion of the surviving dilations isolates the prime reading
exactly. The coefficient at every exponent greater than one vanishes. -/
theorem moebius_siftedPowerMark (g : RootPerm) (r : ZMod 12) (hr : r ^ 2 = 1)
    (k : ℕ) :
    (∑ d ∈ k.divisors with d.Coprime 6, moebius d * siftedPowerMark g r (k / d)) =
      if k = 1 then powerMark g r 1 else 0 := by
  by_cases hk : k.Coprime 6
  · have hf : k.divisors.filter (·.Coprime 6) = k.divisors :=
      filter_true_of_mem fun d hd ↦ hk.of_dvd_left (Nat.dvd_of_mem_divisors hd)
    rw [hf]
    have hs : (∑ d ∈ k.divisors, moebius d) = if k = 1 then 1 else 0 := by
      have h := congrArg (fun f : ArithmeticFunction ℤ ↦ f k) moebius_mul_coe_zeta
      simpa only [coe_mul_zeta_apply, ArithmeticFunction.one_apply] using h
    calc
      _ = ∑ d ∈ k.divisors, moebius d * powerMark g r 1 := by
        apply sum_congr rfl
        intro d hd
        have hdvd := Nat.dvd_of_mem_divisors hd
        have hq := hk.of_dvd_left (Nat.div_dvd_of_dvd hdvd)
        rw [siftedPowerMark_eq g r hr, ite_eq_left hq]
      _ = _ := by rw [← sum_mul, hs]; split_ifs <;> simp
  · have hne : k ≠ 1 := by
      intro h
      subst k
      exact hk (by decide)
    rw [ite_eq_right hne]
    apply sum_eq_zero
    intro d hd
    obtain ⟨hd, hcop⟩ := mem_filter.mp hd
    have hq : ¬ (k / d).Coprime 6 := fun h ↦ hk (by
      rw [← Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)]
      exact Nat.coprime_mul_iff_left.mpr ⟨hcop, h⟩)
    rw [siftedPowerMark_eq g r hr, ite_eq_right hq, mul_zero]

end CylinderWeilTrace

#print axioms CylinderWeilTrace.even_powerMark
#print axioms CylinderWeilTrace.triple_powerMark
#print axioms CylinderWeilTrace.sixth_powerMark
#print axioms CylinderWeilTrace.siftedPowerMark_eq
#print axioms CylinderWeilTrace.moebius_siftedPowerMark
