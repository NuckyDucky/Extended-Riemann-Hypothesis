import LiuMomentEleven

/-! A finite formula for the new weights at rational complex offsets. Reduce
the degree-35 Taylor polynomial modulo the nodal polynomial. Rounding the
result to the nearest tick satisfies the two-tick hypothesis for the exact
interpolation weights without numerical evaluation of cosines or exponentials. -/

open Finset Polynomial Polynomial.Chebyshev
open scoped ComplexConjugate

namespace QuarticModel.LiuMoments
noncomputable section

open DottieFixedIntervals
open private exp_tail_factorial from DottieSignedMoments
open private shape node_spec at_node projected projected_deriv propagatedBound
  from LiuMomentInterpolation
open private anchorNodes anchoredShape anchor_spec card_anchor degree_eleven eleven_node
  from LiuMomentEleven

def expCut (z : ℂ) (m : ℕ) : ℂ[X] :=
  ∑ i ∈ range m, C (z^i / i.factorial) * X^i

private theorem expCut_deriv (z : ℂ) (m : ℕ) :
    derivative (expCut z (m+1)) = C z * expCut z m := by
  rw [expCut, sum_range_succ', derivative_add, pow_zero, pow_zero, mul_one, derivative_C, add_zero,
    derivative_sum, expCut, mul_sum]
  apply sum_congr rfl
  intro i _
  rw [derivative_C_mul, derivative_X_pow, Nat.add_sub_cancel, ← mul_assoc, ← mul_assoc,
    ← Polynomial.C_mul, ← Polynomial.C_mul]
  have hf : (i.factorial:ℂ) ≠ 0 := by positivity
  have hi : (i:ℂ) + 1 ≠ 0 := by exact_mod_cast (show i+1 ≠ 0 by omega)
  rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add_one, pow_succ]
  congr 2
  field_simp

private theorem expCut_jet (z : ℂ) {k m : ℕ} (hk : k ≤ m) :
    derivative^[k] (expCut z m) = C (z^k) * expCut z (m-k) := by
  induction k generalizing m with
  | zero => simp
  | succ k ih =>
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    rw [Function.iterate_succ_apply, expCut_deriv, iterate_derivative_C_mul,
      ih (by omega), Nat.succ_sub_succ_eq_sub, ← mul_assoc, ← Polynomial.C_mul, pow_succ']

private theorem expCut_jet_eval (z x : ℂ) {k m : ℕ} (hk : k ≤ m) :
    (derivative^[k] (expCut z m)).eval x =
      z^k * ∑ i ∈ range (m-k), (z*x)^i / i.factorial := by
  rw [expCut_jet z hk, eval_mul, eval_C, expCut, eval_finsetSum]
  congr 1
  exact sum_congr rfl (fun i _ ↦ by rw [eval_mul, eval_C, eval_pow, eval_X, mul_pow]; ring)

private theorem expCut_jet_zero (z : ℂ) {k : ℕ} (hk : k < 36) :
    (derivative^[k] (expCut z 36)).eval 0 = z^k := by
  rw [expCut_jet_eval _ _ hk.le, mul_zero]
  rw [sum_eq_single 0]
  · simp
  · intro i _ hi
    rw [zero_pow hi, zero_div]
  · exact fun h ↦ False.elim (h (mem_range.mpr (by omega)))

private theorem small_tail {z : ℂ} (hz : ‖z‖ ≤ 67/2048) {x : ℝ}
    (hx : x ∈ Set.Icc 0 22) {k : ℕ} (hk : k ≤ 12) :
    ‖Complex.exp (z*x) - ∑ i ∈ range (36-k), (z*x)^i / i.factorial‖ ≤
      3 / ((24:ℕ).factorial:ℝ) := by
  have ht : ‖z*(x:ℂ)‖ ≤ 1 := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hx.1]
    exact (mul_le_mul hz hx.2 hx.1 (by norm_num)).trans (by norm_num)
  have hp := pow_le_one₀ (norm_nonneg _) ht (n := 36-k)
  have hf : ((24:ℕ).factorial:ℝ) ≤ ((36-k).factorial:ℝ) := by
    exact_mod_cast Nat.factorial_le (by omega : 24 ≤ 36-k)
  have he : Real.exp ‖z*(x:ℂ)‖ ≤ 3 :=
    (Real.exp_le_exp.mpr ht).trans (by linarith only [Real.exp_one_lt_d9])
  refine (exp_tail_factorial _ _).trans ?_
  calc
    _ ≤ 1 / ((24:ℕ).factorial:ℝ) * 3 := by gcongr
    _ = _ := by ring

def coefficientWeight (p : ℂ[X]) (j : ℕ) : ℂ :=
  (-32)^j * (j.factorial * p.coeff j)

private theorem jet_error {z : ℂ} (hz : ‖z‖ ≤ 67/2048)
    {s : Finset ℝ} {n : ℕ} (hcard : s.card = n) (hn : n ≤ 12)
    {p r : ℂ[X]} (hp : p.degree < n) (hr : r.degree < n)
    (hs : ∀ x ∈ s, x ∈ Set.Icc 0 22 ∧ p.eval (x:ℂ) = Complex.exp (z*x) ∧
      r.eval (x:ℂ) = (expCut z 36).eval (x:ℂ))
    {j : ℕ} (hj : j < n) :
    ‖(j.factorial:ℂ) * (r-p).coeff j‖ ≤
      ‖z‖^n * (3/((24:ℕ).factorial:ℝ)) * 22^(n-j) := by
  let B := expCut z 36 - (r-p)
  let v := (j.factorial:ℂ) * (r-p).coeff j
  have hroots : ∀ x ∈ s, x ∈ Set.Icc (0:ℝ) 22 ∧ projected z B 0 0 v 0 x = 0 := by
    intro x hx
    obtain ⟨hi,hp',hr'⟩ := hs x hx
    exact ⟨hi, by simp [projected, B, hp', hr']⟩
  have htop : ∀ x ∈ Set.Icc (0:ℝ) 22, ‖projected z B 0 0 v n x‖ ≤
      ‖v‖ * (‖z‖^n * (3/((24:ℕ).factorial:ℝ))) := by
    intro x hx
    have hzero := iterate_derivative_eq_zero_of_degree_lt
      (degree_sub_le _ _ |>.trans_lt (max_lt hr hp))
    simp only [projected, B, iterate_derivative_sub (f := expCut z 36), hzero, sub_zero,
      zero_mul, expCut_jet_eval z (x:ℂ) (by omega : n ≤ 36), Real.norm_eq_abs]
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [← mul_sub, norm_mul, Complex.norm_conj, norm_mul (z^n), norm_pow]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (small_tail hz hx hn)
      (by positivity)) (norm_nonneg _)
  have he := propagatedBound _ (projected_deriv z B 0 0 v) (by norm_num) hroots
    (by positivity) hcard.ge htop hj.le 0 ⟨le_rfl,by norm_num⟩
  have heq : projected z B 0 0 v j 0 = ‖v‖^2 := by
    rw [projected, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one, zero_mul, sub_zero,
      show B = _ from rfl, iterate_derivative_sub, eval_sub, expCut_jet_zero _ (by omega : j < 36),
      sub_sub_cancel, ← coeff_zero_eq_eval_zero, coeff_iterate_derivative, zero_add,
      Nat.descFactorial_self, nsmul_eq_mul]
    change (conj v * v).re = _
    rw [Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
  rw [heq, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)] at he
  change ‖v‖ ≤ _
  by_cases hv : v = 0
  · rw [hv, norm_zero]
    positivity
  apply le_of_mul_le_mul_left _ (norm_pos_iff.mpr hv)
  rwa [← sq, ← mul_assoc]

/-- Division by the nodal polynomial is exact in the coefficient field.
For rational real and imaginary parts of z this needs only rational arithmetic. -/
def finitePolynomial (z : ℂ) (q : ℂ[X]) : ℂ[X] := expCut z 36 % q

private theorem finite_error {z : ℂ} (hz : ‖z‖ ≤ 67/2048)
    {s : Finset ℝ} {n : ℕ} (hcard : s.card = n) (hn : n ≤ 12)
    {p q : ℂ[X]} (hp : p.degree < n) (hq : q.natDegree = n)
    (hs : ∀ x ∈ s, x ∈ Set.Icc 0 22 ∧ p.eval (x:ℂ) = Complex.exp (z*x) ∧
      q.eval (x:ℂ) = 0) {j : ℕ} (hj : j < n) :
    ‖coefficientWeight (finitePolynomial z q) j - coefficientWeight p j‖ ≤ 1 / (scale:ℝ) := by
  have hne : q ≠ 0 := by
    intro h
    rw [h, natDegree_zero] at hq
    omega
  have hr : (finitePolynomial z q).degree < n := by
    have hh := degree_mod_lt (expCut z 36) hne
    rwa [degree_eq_natDegree hne, hq] at hh
  have hs' : ∀ x ∈ s, x ∈ Set.Icc 0 22 ∧ p.eval (x:ℂ) = Complex.exp (z*x) ∧
      (finitePolynomial z q).eval (x:ℂ) = (expCut z 36).eval (x:ℂ) := by
    intro x hx
    obtain ⟨hi,he,h0⟩ := hs x hx
    refine ⟨hi, he, ?_⟩
    rw [finitePolynomial, EuclideanDomain.mod_eq_sub_mul_div, eval_sub, eval_mul, h0, zero_mul,
      sub_zero]
  have hj' := jet_error hz hcard hn hp hr hs' hj
  rw [coefficientWeight, coefficientWeight, ← mul_sub, ← mul_sub, ← coeff_sub, norm_mul,
    norm_pow, norm_neg, Complex.norm_ofNat]
  refine (mul_le_mul_of_nonneg_left hj' (by positivity)).trans ?_
  calc
    _ = ((32:ℝ)^j * 22^(n-j)) * ‖z‖^n * (3/((24:ℕ).factorial:ℝ)) := by ring
    _ ≤ ((32:ℝ)^j * 32^(n-j)) * (67/2048)^n * (3/((24:ℕ).factorial:ℝ)) := by gcongr; norm_num
    _ = ((32:ℝ)*(67/2048))^n * (3/((24:ℕ).factorial:ℝ)) := by
      rw [← pow_add, Nat.add_sub_of_le hj.le, mul_pow]
    _ ≤ ((32:ℝ)*(67/2048))^12 * (3/((24:ℕ).factorial:ℝ)) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hn) (by positivity)
    _ ≤ _ := by norm_num [scale, Nat.factorial]

/-- Each coordinate is rounded to a nearest multiple of 2^(-64), with ties
toward positive infinity. These ticks satisfy a one-unit complex error. -/
def nearest (z : ℂ) : ℤ × ℤ :=
  (⌊z.re * (scale:ℝ) + 1/2⌋, ⌊z.im * (scale:ℝ) + 1/2⌋)

private theorem nearest_component (x : ℝ) :
    |x - (⌊x*(scale:ℝ)+1/2⌋:ℝ)/scale| ≤ (1/2)/(scale:ℝ) := by
  have h := Int.floor_le (x*(scale:ℝ)+1/2)
  have h' := Int.lt_floor_add_one (x*(scale:ℝ)+1/2)
  rw [abs_le, ← neg_div, le_sub_iff_add_le, ← add_div, div_le_iff₀ real_scale_pos,
    sub_le_iff_le_add, ← add_div, le_div_iff₀ real_scale_pos]
  constructor <;> linarith only [h,h']

theorem nearest_error (z : ℂ) : ‖z - decode (nearest z)‖ ≤ 1 / (scale:ℝ) := by
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  refine (add_le_add (nearest_component z.re) (nearest_component z.im)).trans_eq ?_
  ring

private theorem nearest_transfer {v z : ℂ} (h : ‖v-z‖ ≤ 1 / (scale:ℝ)) :
    ‖z - decode (nearest v)‖ ≤ 2 / (scale:ℝ) := by
  rw [norm_sub_rev] at h
  refine (norm_sub_le_norm_sub_add_norm_sub z v _).trans ?_
  exact (add_le_add h (nearest_error _)).trans_eq (by ring)

def twelveWeightTicks (d : ℂ) (j : ℕ) : ℤ × ℤ :=
  nearest (coefficientWeight (finitePolynomial (-d) (shape 11 12)) j)

def elevenWeightTicks (d : ℂ) (j : ℕ) : ℤ × ℤ :=
  nearest (coefficientWeight (finitePolynomial (-d) anchoredShape) j)

theorem twelve_weight_ticks {d : ℂ} (hd : ‖d‖ ≤ 67/2048) {j : ℕ} (hj : j < 12) :
    ‖weight 11 12 d j - decode (twelveWeightTicks d j)‖ ≤ 2 / (scale:ℝ) := by
  apply nearest_transfer
  refine finite_error (z := -d) (p := interpolant 11 12 (-d))
    (q := shape 11 12) (by rwa [norm_neg]) (card_nodes (by norm_num : (0:ℝ) < 11) 12)
    le_rfl (degree_interpolant (by norm_num) 12 (-d)) ?_ ?_ hj
  · rw [shape, natDegree_comp, natDegree_sub_C, natDegree_C_mul_X _ (by norm_num),
      natDegree_T, Int.natAbs_natCast, mul_one]
  · intro x hx
    obtain ⟨hi,h0⟩ := node_spec (by norm_num) 12 hx
    exact ⟨by norm_num at hi; exact hi, at_node _ _ _ hx, h0⟩

theorem eleven_weight_ticks {d : ℂ} (hd : ‖d‖ ≤ 1/32) {j : ℕ} (hj : j < 11) :
    ‖elevenWeight d j - decode (elevenWeightTicks d j)‖ ≤ 2 / (scale:ℝ) := by
  apply nearest_transfer
  refine finite_error (z := -d) (p := elevenInterpolant (-d))
    (q := anchoredShape) (by rw [norm_neg]; exact hd.trans (by norm_num))
    card_anchor (by decide) (degree_eleven (-d)) ?_ ?_ hj
  · rw [anchoredShape, mul_comm (Polynomial.C (endpoint:ℂ)), ← mul_sub, natDegree_mul,
      natDegree_sub_C, natDegree_X, shape, natDegree_comp, natDegree_sub_C,
      natDegree_C_mul_X _ (by norm_num), natDegree_T, Int.natAbs_natCast]
    · intro he
      have hh := congrArg Polynomial.natDegree he
      rw [shape, natDegree_comp, natDegree_sub_C, natDegree_C_mul_X _ (by norm_num),
        natDegree_T, Int.natAbs_natCast, natDegree_zero] at hh
      norm_num at hh
    · exact X_sub_C_ne_zero _
  · intro x hx
    obtain ⟨hi,h0⟩ := anchor_spec hx
    exact ⟨⟨hi.1, hi.2.trans (by norm_num [endpoint])⟩, eleven_node _ hx, h0⟩

theorem finite_twelve {d : ℂ} (hd : ‖d‖ ≤ 67/2048) (m : ℕ → ℤ × ℤ)
    (hm : ∀ j < 12, ‖inputMoment j - decode (m j)‖ ≤ 2 / (scale:ℝ)) :
    ‖signedDirichletPolynomial archivedLatticeCoeff dottiePrefixEnd (dottieSharpCenter+d) -
      decode (integerDot m (twelveWeightTicks d))‖ < 850 / 10^15 :=
  integer_twelve hd m _ hm (fun _ hj ↦ twelve_weight_ticks hd hj)

theorem finite_eleven {d : ℂ} (hd : ‖d‖ ≤ 1/32) (m : ℕ → ℤ × ℤ)
    (hm : ∀ j < 11, ‖inputMoment j - decode (m j)‖ ≤ 2 / (scale:ℝ)) :
    ‖signedDirichletPolynomial archivedLatticeCoeff dottiePrefixEnd (dottieSharpCenter+d) -
      decode (elevenDot m (elevenWeightTicks d))‖ < 935 / 10^14 :=
  integer_eleven hd m _ hm (fun _ hj ↦ eleven_weight_ticks hd hj)

end
end QuarticModel.LiuMoments
