import Discriminant23ModulusWindowBalance
import ReturnWordCancellation
import Mathlib.NumberTheory.DirichletCharacter.Orthogonality

/-! The three chronological swaps can mark the cubic Frobenius phases.
The ordered quaternion reading keeps the full cutoff score and the score
for a specified set of primes at the same cutoff. -/

namespace SuperZetaResearch.Discriminant23SplitMass

open FieldTarget Finset RampPrimeWindow SuperZeta.Reciprocal
open scoped Classical

noncomputable section

local notation "F23" => (discriminant23QuadraticSubfield : Type)
local notation "L23" => Discriminant23GaloisField

def cubicTurnGap (d : ℂ) : ℂ :=
  turnWordGap d (fun bit ↦ if bit then 1 else 0) (fun _ ↦ []) 3

theorem cubicTurnGap_eq_product (d : ℂ) :
    cubicTurnGap d = (1 - d) * (1 - d ^ 2) * (1 - d ^ 4) := by
  unfold cubicTurnGap
  rw [turnWordGap_empty]
  norm_num [Finset.prod_range_succ]

theorem cubicTurnGap_eq {d : ℂ} (hd : d ^ 3 = 1) :
    cubicTurnGap d = 3 * (1 - d) := by
  have h₄ : d ^ 4 = d := by rw [show 4 = 3 + 1 by rfl, pow_succ, hd, one_mul]
  rw [cubicTurnGap_eq_product, h₄]
  calc
    _ = (2 - d - d ^ 2) * (1 - d) := by
      congr 1
      linear_combination hd
    _ = _ := by linear_combination hd

private theorem root_sum_eq_zero {d : ℂ} (hd : d ^ 3 = 1) (hne : d ≠ 1) :
    d ^ 2 + d + 1 = 0 := by
  have h : (d - 1) * (d ^ 2 + d + 1) = 0 := by linear_combination hd
  exact (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hne)

theorem cubicTurnGap_sq_of_ne_one {d : ℂ} (hd : d ^ 3 = 1) (hne : d ≠ 1) :
    cubicTurnGap d ^ 2 = -27 * d := by
  rw [cubicTurnGap_eq hd]
  linear_combination 9 * root_sum_eq_zero hd hne

def decodeCubicTurnGapSquare (z : ℂ) : ℂ := if z = 0 then 1 else -z / 27

theorem decodeCubicTurnGapSquare_sq {d : ℂ} (hd : d ^ 3 = 1) :
    decodeCubicTurnGapSquare (cubicTurnGap d ^ 2) = d := by
  by_cases h : d = 1
  · subst d
    have hGap := cubicTurnGap_eq (d := 1) (by norm_num)
    norm_num [decodeCubicTurnGapSquare, hGap]
  · have hZero : d ≠ 0 := fun h' ↦ by simp [h'] at hd
    rw [cubicTurnGap_sq_of_ne_one hd h, decodeCubicTurnGapSquare,
      ite_eq_right (mul_ne_zero (by norm_num) hZero)]
    ring

theorem cubicTurnGap_re {d : ℂ} (hd : d ^ 3 = 1) :
    (cubicTurnGap d).re = if d = 1 then 0 else 9 / 2 := by
  rw [cubicTurnGap_eq hd]
  split_ifs with h
  · simp [h]
  · have hRoots := root_sum_eq_zero hd h
    have hre := congrArg Complex.re hRoots
    simp only [pow_two, Complex.mul_re, Complex.add_re, Complex.zero_re, Complex.one_re] at hre
    have hne : d.im ≠ 0 := by
      intro him
      simp only [him, mul_zero, sub_zero] at hre
      nlinarith [sq_nonneg (d.re + 1 / 2)]
    have him := congrArg Complex.im hRoots
    simp only [pow_two, Complex.mul_im, Complex.add_im, Complex.zero_im, Complex.one_im, add_zero] at him
    have hprod : d.im * (2 * d.re + 1) = 0 := by linear_combination him
    have hr := (mul_eq_zero.mp hprod).resolve_left hne
    norm_num [Complex.mul_re, Complex.sub_re]
    linarith

/-- The real part of the first complex slot stores the full score. Its
imaginary part stores the quadratic split mass of the selected primes. -/
def cubicWindowPaint (x : ℝ) (target : ℕ → Bool) (d : ℕ → ℂ) : Quaternion ℝ :=
  let selected := (relativeGoodSplitPrimes F23 L23 ⌊2 * x⌋₊).filter (fun p ↦ target p)
  packPaint ⟨relativeGoodTwoCutoffScore F23 L23 x, twoCutoffPrimeMass selected x⟩
    (∑ p ∈ selected, ((twoCutoffWeight (x / p) * Real.log p : ℝ) : ℂ) * cubicTurnGap (d p))

theorem read_cubicWindowPaint {c : ℝ} (hc : 1 < c) (u : ℝ)
    (target : ℕ → Bool) (d : ℕ → ℂ)
    (hPhase : ∀ p ∈ relativeGoodSplitPrimes F23 L23 ⌊2 * Real.exp u⌋₊, d p ^ 3 = 1)
    (hIdentity : ∀ p ∈ relativeGoodSplitPrimes F23 L23 ⌊2 * Real.exp u⌋₊,
      d p = 1 ↔ rationalPrimeSplitsCompletely L23 p) :
    let x := Real.exp u
    let selected := (relativeGoodSplitPrimes F23 L23 ⌊2 * x⌋₊).filter (fun p ↦ target p)
    let reading := readPaint (cubicWindowPaint x target d)
    reading.1.re = 2 * classPrimeContourReading c u ∧
      4 / 3 * reading.2.re - 4 * reading.1.im =
        6 * twoCutoffPrimeMass (selected.filter (fun p ↦ ¬ rationalPrimeSplitsCompletely L23 p)) x -
          4 * twoCutoffPrimeMass selected x := by
  dsimp only
  rw [cubicWindowPaint, readPaint_pack]
  constructor
  · exact classPrimeContourReading_eq_score hc u
  · set x := Real.exp u
    set s := (relativeGoodSplitPrimes F23 L23 ⌊2 * x⌋₊).filter (fun p ↦ target p) with hs
    let w (p : ℕ) : ℝ := twoCutoffWeight (x / p) * Real.log p
    change 4 / 3 * (∑ p ∈ s, (w p : ℂ) * cubicTurnGap (d p)).re -
        4 * twoCutoffPrimeMass s x =
        6 * twoCutoffPrimeMass (s.filter (fun p ↦ ¬ rationalPrimeSplitsCompletely L23 p)) x -
          4 * twoCutoffPrimeMass s x
    congr 1
    change _ = 6 * (∑ p ∈ s.filter (fun p ↦ ¬ rationalPrimeSplitsCompletely L23 p), w p)
    have hRe : (∑ p ∈ s, (w p : ℂ) * cubicTurnGap (d p)).re =
        ∑ p ∈ s, w p * (cubicTurnGap (d p)).re := by
      change Complex.reCLM (∑ p ∈ s, (w p : ℂ) * cubicTurnGap (d p)) = _
      rw [map_sum]
      apply sum_congr rfl
      intro p _
      exact Complex.re_ofReal_mul _ _
    have hFiltered : (∑ p ∈ s.filter (fun p ↦ ¬ rationalPrimeSplitsCompletely L23 p), w p) =
        ∑ p ∈ s, if ¬ rationalPrimeSplitsCompletely L23 p then w p else 0 := sum_filter ..
    rw [hRe, hFiltered, mul_sum, mul_sum]
    apply sum_congr rfl
    intro p hp
    have hp' : p ∈ relativeGoodSplitPrimes F23 L23 ⌊2 * Real.exp u⌋₊ :=
      (mem_filter.mp (hs ▸ hp)).1
    rw [cubicTurnGap_re (hPhase p hp')]
    by_cases h : rationalPrimeSplitsCompletely L23 p
    · simp [h, (hIdentity p hp').mpr h]
    · have hne : d p ≠ 1 := fun hd ↦ h ((hIdentity p hp').mp hd)
      norm_num [h, hne]; ring

/-- Modulus 23 selects an individual residue in any weighted prime sum. -/
theorem mod23_residue_sum (s : Finset ℕ) (f : ℕ → ℂ) {a : ZMod 23} (ha : IsUnit a) :
    (∑ p ∈ s.filter (fun (p : ℕ) ↦ (p : ZMod 23) = a), f p) =
      (∑ ψ : DirichletCharacter ℂ 23, ψ a⁻¹ * (∑ p ∈ s, ψ (p : ZMod 23) * f p)) / 22 := by
  apply (eq_div_iff (by norm_num : (22 : ℂ) ≠ 0)).mpr
  simp only [sum_mul, sum_filter, mul_sum, ← mul_assoc]
  rw [sum_comm]
  apply sum_congr rfl
  intro p _
  rw [← sum_mul, DirichletCharacter.sum_char_inv_mul_char_eq ℂ ha]
  have h : Nat.totient 23 = 22 := by decide +kernel
  rw [h]
  by_cases hpa : (p : ZMod 23) = a
  · rw [ite_eq_left hpa, ite_eq_left hpa.symm]
    norm_num; ring
  · rw [ite_eq_right hpa, ite_eq_right (Ne.symm hpa), zero_mul, zero_mul]

#print axioms cubicTurnGap_eq_product
#print axioms decodeCubicTurnGapSquare_sq
#print axioms read_cubicWindowPaint
#print axioms mod23_residue_sum

end
end SuperZetaResearch.Discriminant23SplitMass
