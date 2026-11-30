import QuaternionPlaceMatrices
import SuperZeta.Reciprocal
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.NumberTheory.Zsqrtd.QuadraticReciprocity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! The same quaternion action exchanges quadratic places and the two
reciprocal returns on the imaginary parameter axis. -/

namespace FieldTarget.QuaternionDottieSwap

open QuaternionPlaceMatrices SuperZeta.Reciprocal
open scoped ComplexConjugate

theorem norm_two_prime_swaps (a b : ℤ) :
    Quaternion.normSq (⟨0, 1, 0, 1⟩ : Quaternion ℤ) = 2 ∧
      Irreducible (⟨0, 1, 0, 1⟩ : Quaternion ℤ) ∧
      quadraticPlane a b * (⟨0, 1, 0, 1⟩ : Quaternion ℤ) =
        (⟨0, 1, 0, 1⟩ : Quaternion ℤ) * quadraticPlane a (-b) := by
  have h : Quaternion.normSq (⟨0, 1, 0, 1⟩ : Quaternion ℤ) = 2 := by
    norm_num [Quaternion.normSq_def']
  exact ⟨h, intQuaternion_irreducible_of_prime_norm (h ▸ (by decide +kernel)),
    perpendicular_swaps a b 1 1⟩

theorem norm_five_square_and_fourth :
    (normFive : Quaternion ℤ) ^ 2 = quadraticPlane (-5) 0 ∧
      (normFive : Quaternion ℤ) ^ 4 = quadraticPlane 25 0 := by
  have hsq : (normFive : Quaternion ℤ) ^ 2 = quadraticPlane (-5) 0 := by
    rw [pow_two]
    apply Quaternion.ext <;> norm_num [normFive, quadraticPlane]
  refine ⟨hsq, ?_⟩
  rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, hsq, pow_two]
  apply Quaternion.ext <;> norm_num [quadraticPlane]

theorem quaternion_factorization_of_gaussian_prime_three :
    Prime (3 : GaussianInt) ∧
      Quaternion.normSq (⟨1, 1, 1, 0⟩ : Quaternion ℤ) = 3 ∧
      Irreducible (⟨1, 1, 1, 0⟩ : Quaternion ℤ) ∧
      Irreducible (⟨1, -1, -1, 0⟩ : Quaternion ℤ) ∧
      (⟨1, 1, 1, 0⟩ : Quaternion ℤ) * ⟨1, -1, -1, 0⟩ = quadraticPlane 3 0 := by
  let _ : Fact (Nat.Prime 3) := ⟨by decide +kernel⟩
  have hp : Prime (3 : GaussianInt) :=
    GaussianInt.prime_of_nat_prime_of_mod_four_eq_three 3 (by decide)
  have ha : Quaternion.normSq (⟨1, 1, 1, 0⟩ : Quaternion ℤ) = 3 := by
    norm_num [Quaternion.normSq_def']
  have hb : Quaternion.normSq (⟨1, -1, -1, 0⟩ : Quaternion ℤ) = 3 := by
    norm_num [Quaternion.normSq_def']
  refine ⟨hp, ha, intQuaternion_irreducible_of_prime_norm (ha ▸ (by decide +kernel)),
    intQuaternion_irreducible_of_prime_norm (hb ▸ (by decide +kernel)), ?_⟩
  apply Quaternion.ext <;> norm_num [quadraticPlane]

def embedInJPlane (z : ℂ) : Quaternion ℝ := quadraticPlane z.re z.im

theorem conjugate_scalarReturn (L z : ℂ) :
    conj (scalarReturn L z) = scalarReturn (conj L) (conj z) := by
  simp [scalarReturn, ← Complex.exp_conj]

/-- The arithmetic swap implements the analytic sign exchange on the
imaginary parameter axis, with the input conjugated as well. -/
theorem reciprocal_returns_exchange {L : ℂ} (hL : conj L = -L) (z : ℂ) (c d : ℝ) :
    embedInJPlane (scalarReturn L z) * (⟨0, c, 0, d⟩ : Quaternion ℝ) =
      (⟨0, c, 0, d⟩ : Quaternion ℝ) * embedInJPlane (scalarReturn (-L) (conj z)) := by
  rw [← hL, ← conjugate_scalarReturn]
  exact perpendicular_swaps _ _ _ _

theorem no_reciprocal_step_squares_conjugate_unit_pair {z : ℂ} (hz : ‖z‖ = 1)
    (hr : z.re ≠ 0) (hi : z.im ≠ 0) (L : ℂ) :
    step L (z, conj z) ≠ (z ^ 2, (conj z) ^ 2) := by
  intro h
  have hplus : ‖Complex.exp (L * conj z)‖ = 1 := by
    simpa only [step, norm_pow, hz, one_pow] using
      congrArg (fun p : ℂ × ℂ ↦ ‖p.1‖) h
  have hminus : ‖Complex.exp (-L * z)‖ = 1 := by
    simpa only [step, norm_pow, Complex.norm_conj, hz, one_pow] using
      congrArg (fun p : ℂ × ℂ ↦ ‖p.2‖) h
  rw [Complex.norm_exp, Real.exp_eq_one_iff] at hplus hminus
  simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im,
    Complex.neg_re, Complex.neg_im] at hplus hminus
  have hreal : L.re * z.re = 0 := by linarith
  have himag : L.im * z.im = 0 := by linarith
  have hzero : L = 0 := Complex.ext
    ((mul_eq_zero.mp hreal).resolve_right hr) ((mul_eq_zero.mp himag).resolve_right hi)
  have hsquare : z ^ 2 = 1 := by
    simpa [step, hzero] using (congrArg Prod.fst h).symm
  have him := congrArg Complex.im hsquare
  rw [pow_two, Complex.mul_im, Complex.one_im] at him
  have hm : z.re * z.im = 0 := by linarith
  exact hr ((mul_eq_zero.mp hm).resolve_right hi)

noncomputable def unitAt73 : ℂ := ⟨3 / Real.sqrt 73, 8 / Real.sqrt 73⟩

private theorem unitAt73_norm : ‖unitAt73‖ = 1 := by
  have hs : 0 < Real.sqrt 73 := Real.sqrt_pos.2 (by norm_num)
  have hnormSq : Complex.normSq unitAt73 = 1 := by
    change (3 / Real.sqrt 73) * (3 / Real.sqrt 73) +
      (8 / Real.sqrt 73) * (8 / Real.sqrt 73) = 1
    field_simp [hs.ne']
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 73)]
  rw [Complex.norm_def, hnormSq, Real.sqrt_one]

theorem reciprocal_cap_realizes_normalized_places_at_73 :
    (Complex.log unitAt73).re = 0 ∧
      step (Complex.log unitAt73) (1, 1) = (unitAt73, conj unitAt73) := by
  have hne : unitAt73 ≠ 0 := by
    intro h
    have hn := unitAt73_norm
    simp [h] at hn
  have hinv : unitAt73⁻¹ = conj unitAt73 := inv_eq_of_mul_eq_one_right (by
    simp only [Complex.mul_conj', unitAt73_norm, Complex.ofReal_one, one_pow])
  refine ⟨by rw [Complex.log_re, unitAt73_norm, Real.log_one], ?_⟩
  change (Complex.exp (Complex.log unitAt73 * 1), Complex.exp (-(Complex.log unitAt73) * 1)) = _
  rw [mul_one, mul_one, Complex.exp_neg, Complex.exp_log hne, hinv]

theorem no_reciprocal_step_squares_normalized_places_at_73 (L : ℂ) :
    step L (unitAt73, conj unitAt73) ≠ (unitAt73 ^ 2, (conj unitAt73) ^ 2) := by
  apply no_reciprocal_step_squares_conjugate_unit_pair unitAt73_norm _ _ L
  · change 3 / Real.sqrt 73 ≠ 0
    positivity
  · change 8 / Real.sqrt 73 ≠ 0
    positivity

#print axioms norm_two_prime_swaps
#print axioms norm_five_square_and_fourth
#print axioms quaternion_factorization_of_gaussian_prime_three
#print axioms reciprocal_returns_exchange
#print axioms reciprocal_cap_realizes_normalized_places_at_73
#print axioms no_reciprocal_step_squares_normalized_places_at_73

end FieldTarget.QuaternionDottieSwap
