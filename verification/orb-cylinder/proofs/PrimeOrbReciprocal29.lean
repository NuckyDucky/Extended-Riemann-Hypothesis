import LiuAverage

/-! Dyadic central binomial readings and the Gaussian translation.
No estimate for the number of primes in a short interval is used here. -/

noncomputable section
namespace FieldTarget.Reciprocal
open Finset Real LiuPrime LiuAverage

def digit (p j : ℕ) : ℕ := (2^(j+1) / p) % 2

def beta (p J : ℕ) : ℝ := ((2^J / p : ℕ) : ℝ) / 2^J

def sample (J : ℕ) (f : ℕ → ℝ) : ℝ :=
  ∑ j ∈ range J, f (2^j) / 2^(j+1)

theorem digit_step (p j : ℕ) :
    2^(j+1) / p = digit p j + 2 * (2^j / p) := by
  have h : (2^(j+1) / p) / 2 = 2^j / p := by
    rw [Nat.div_div_eq_div_mul, Nat.mul_comm p 2, ← Nat.div_div_eq_div_mul,
      pow_succ, Nat.mul_div_cancel _ (by decide : 0 < 2)]
  rw [digit, ← h]
  exact (Nat.mod_add_div _ _).symm

theorem binary {p : ℕ} (hp : 1 < p) (J : ℕ) :
    (∑ j ∈ range J, (digit p j : ℝ) / 2^(j+1)) = beta p J := by
  induction J with
  | zero => simp [beta, Nat.div_eq_of_lt hp]
  | succ J ih =>
    rw [sum_range_succ, ih, beta, beta, digit_step, Nat.cast_add, Nat.cast_mul,
      show (2:ℝ)^(J+1) = 2^J*2 by rw [pow_succ]]
    norm_num only [Nat.cast_ofNat]
    field_simp
    <;> ring

theorem remainder {p : ℕ} (hp : 0 < p) (J : ℕ) :
    0 ≤ 1 - (p:ℝ) * beta p J ∧ 1 - (p:ℝ) * beta p J < (p:ℝ) / 2^J := by
  have h : ((2^J % p : ℕ) : ℝ) + (p:ℝ) * ((2^J / p : ℕ) : ℝ) = 2^J := by
    exact_mod_cast Nat.mod_add_div (2^J) p
  have r : ((2^J % p : ℕ) : ℝ) < p := by exact_mod_cast Nat.mod_lt (2^J) hp
  have e : 1 - (p:ℝ) * beta p J = ((2^J % p : ℕ) : ℝ) / 2^J := by
    unfold beta
    rw [← mul_div_assoc, sub_eq_iff_eq_add, ← add_div, h, div_self (by positivity)]
  rw [e]
  exact ⟨by positivity, (div_lt_div_iff_of_pos_right (by positivity)).mpr r⟩

theorem bit_weight (J : ℕ) :
    (∑ j ∈ range J, 1 / (2:ℝ)^(j+1)) = 1 - 1 / 2^J := by
  induction J with
  | zero => simp
  | succ J ih =>
    rw [sum_range_succ, ih, pow_succ]
    field_simp
    <;> ring

theorem sample_error (J : ℕ) (f g : ℕ → ℝ) {e : ℝ} (he : 0 ≤ e)
    (h : ∀ j < J, |f (2^j) - g (2^j)| ≤ e) :
    |sample J f - sample J g| ≤ e := by
  rw [sample, sample, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ j ∈ range J, e * (1/(2:ℝ)^(j+1)) := by
      refine sum_le_sum fun j hj => ?_
      rw [← sub_div, abs_div, abs_of_pos (by positivity : 0 < (2:ℝ)^(j+1)),
        ← mul_div_assoc, mul_one]
      exact div_le_div_of_nonneg_right (h j (mem_range.mp hj)) (by positivity)
    _ ≤ e := by
      rw [← Finset.mul_sum, bit_weight, mul_sub, mul_one]
      exact sub_le_self _ (by positivity)

theorem end_le {j J : ℕ} (hj : j ∈ range J) : 2 * 2^j ≤ (2:ℕ)^J := by
  rw [Nat.mul_comm, ← pow_succ]
  exact Nat.pow_le_pow_right (by decide) (mem_range.mp hj)

theorem sample_row {H : ℝ} (hH : H ≠ 0) (P : Finset Nat.Primes)
    (f : Nat.Primes → ℝ) (J : ℕ) (hp : ∀ p ∈ P, 2^J < p.val^2) :
    sample J (row H P f) = ∑ p ∈ P, f p * beta p.val J := by
  unfold sample row
  simp_rw [decode_eq hH, Finset.sum_div]
  rw [sum_comm]
  refine sum_congr rfl fun p hP => ?_
  rw [← binary p.property.one_lt, Finset.mul_sum]
  refine sum_congr rfl fun j hj => ?_
  rw [carry_eq p _ ((end_le hj).trans_lt (hp p hP)), carry, digit,
    pow_succ (2:ℕ) j, Nat.mul_comm (2^j) 2, mul_div_assoc]

theorem sample_paint (K : Type) [Field K] [NumberField K]
    (D : ℕ) (δ T : ℝ) (i : ℕ) (P : Finset Nat.Primes)
    (hD : ∀ p ∈ P, Split K p ↔ p.val ∣ D)
    (J : ℕ) (hp : ∀ p ∈ P, 2^J < p.val^2) :
    sample J (paintRow (Module.finrank ℚ K) D δ T i P) =
      ∑ p ∈ P, coeff K δ T i p * beta p.val J := by
  rw [← sample_row dottie_pos.ne' P (coeff K δ T i) J hp]
  unfold sample
  exact sum_congr rfl fun j hj =>
    congrArg (fun t : ℝ => t / 2^(j+1))
      (paint_eq K D δ T i P hD (2^j) fun p hP => (end_le hj).trans_lt (hp p hP))

theorem changed_weight {H : ℝ} (hH : H ≠ 0) (P : Finset Nat.Primes)
    (f : Nat.Primes → ℝ) (J : ℕ) (hp : ∀ p ∈ P, 2^J < p.val^2) :
    |sample J (row H P (fun p => ((p.val:ℝ)-1) * f p)) / 2 -
      ∑ p ∈ P, f p * density p| ≤
      ∑ p ∈ P, |f p| * ((p.val:ℝ)/2^(J+1)) := by
  rw [sample_row hH P _ J hp, Finset.sum_div, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun p _ => ?_)
  have hpos : (0:ℝ) < p.val := by exact_mod_cast p.property.pos
  have h := remainder p.property.pos J
  have e : ((p.val:ℝ)-1)*f p*beta p.val J / 2 - f p * density p =
      -(f p * (density p * (1 - p.val * beta p.val J))) := by
    unfold density
    field_simp
    <;> ring
  rw [e, abs_neg, abs_mul, abs_of_nonneg (mul_nonneg
    (show 0 ≤ density p by linarith [(density_bounds p).1]) h.1)]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  calc
    _ ≤ (1/2:ℝ) * ((p.val:ℝ) / 2^J) :=
      mul_le_mul (density_bounds p).2 h.2.le h.1 (by norm_num)
    _ = _ := by rw [pow_succ]; ring

theorem tilt {v : ℝ} (hv : 0 < v) (c : ℝ) (p : Nat.Primes) :
    exp (c+v/2) * gaussian v (log p.val - (c+v)) =
      (p.val:ℝ) * gaussian v (log p.val-c) := by
  have hp : (0:ℝ) < p.val := by exact_mod_cast p.property.pos
  rw [gaussian, gaussian, ← mul_div_assoc, ← mul_div_assoc, ← Real.exp_add,
    show c + v/2 + -(log p.val - (c+v))^2 / (2*v) =
      log p.val + -(log p.val-c)^2 / (2*v) by field_simp <;> ring,
    Real.exp_add, Real.exp_log hp]

theorem translated {v : ℝ} (hv : 0 < v) (c : ℝ) (P : Finset Nat.Primes)
    (f : Nat.Primes → ℝ) (J : ℕ) :
    |exp (c+v/2) * (∑ p ∈ P, f p * beta p.val J * gaussian v (log p.val - (c+v))) / 2 -
      ∑ p ∈ P, f p * gaussian v (log p.val - c) * density p| ≤
      ∑ p ∈ P, |f p * gaussian v (log p.val - c)| *
        (((p.val:ℝ) / 2^J + 1 / p.val) / 2) := by
  rw [Finset.mul_sum, Finset.sum_div, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun p _ => ?_)
  have hp : (0:ℝ) < p.val := by exact_mod_cast p.property.pos
  have h := remainder p.property.pos J
  let z := f p * gaussian v (log p.val - c)
  have e : exp (c+v/2) * (f p * beta p.val J * gaussian v (log p.val - (c+v))) / 2 -
      f p * gaussian v (log p.val - c) * density p =
      z * ((1 / (p.val:ℝ) - (1 - (p.val:ℝ) * beta p.val J))/2) := by
    rw [mul_left_comm (exp _) _ (gaussian _ _), tilt hv]
    unfold z density
    field_simp
    <;> ring
  rw [e, abs_mul, abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2)]
  refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ?_ (by norm_num)) (abs_nonneg _)
  refine (abs_sub _ _).trans ?_
  rw [abs_of_pos (by positivity : 0 < 1 / (p.val:ℝ)), abs_of_nonneg h.1, add_comm]
  linarith only [h.2]

end FieldTarget.Reciprocal
end
#print axioms FieldTarget.Reciprocal.binary
#print axioms FieldTarget.Reciprocal.remainder
#print axioms FieldTarget.Reciprocal.sample_error
#print axioms FieldTarget.Reciprocal.sample_row
#print axioms FieldTarget.Reciprocal.sample_paint
#print axioms FieldTarget.Reciprocal.changed_weight
#print axioms FieldTarget.Reciprocal.tilt
#print axioms FieldTarget.Reciprocal.translated

