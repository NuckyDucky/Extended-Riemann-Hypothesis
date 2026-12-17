import LiuMomentRounding

/-! Eleven global moments suffice on the actual Dottie circle. Include the
right endpoint as one node. The extra factor L - log n in the pointwise error
is then inexpensive on average by the prefix mass estimate. -/

open Finset Polynomial Polynomial.Chebyshev
open scoped ComplexConjugate

namespace QuarticModel.LiuMoments

open SuperZeta.StirlingCorrection DottieFixedIntervals
open private signedTerm signedTerm_shift signedTerm_norm from DottieSignedMoments
open private dottie_sharp_reflected_offset from DottieSharpCircleMoments
open private shape shape_eval shape_top node_spec projected projected_deriv projected_top
  derivativeZero propagatedBound from LiuMomentInterpolation
open private log_mem from LiuMomentCorrection
open private product_error from LiuMomentRounding

noncomputable section

/-- An upper endpoint for the logarithms of all archived terms. -/
def endpoint : ℝ := 2 * (53/5)

private theorem endpoint_pos : 0 < endpoint := by norm_num [endpoint]

private theorem terminal_log :
    Real.log (dottiePrefixEnd:ℝ) ≤ endpoint ∧
    endpoint - Real.log (dottiePrefixEnd:ℝ) ≤ 1/2 := by
  have hu : (dottiePrefixEnd:ℝ) ≤ 3*2^29 := by norm_num [dottiePrefixEnd]
  have hl : (2:ℝ)^30 ≤ dottiePrefixEnd := by norm_num [dottiePrefixEnd]
  have hu' := Real.log_le_log (by norm_num [dottiePrefixEnd]) hu
  have hl' := Real.log_le_log (by positivity) hl
  rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow] at hu'
  rw [Real.log_pow] at hl'
  unfold endpoint
  norm_num at hu' hl'
  exact ⟨by linarith only [hu', Real.log_three_lt_d9, Real.log_two_lt_d9],
    by linarith only [hl', Real.log_two_gt_d9]⟩

private theorem root_increment {x : ℝ} (hx : 0 < x) :
    2 * Real.sqrt x * (Real.log (x+1) - Real.log x) ≤
      4 * (Real.sqrt (x+1) - Real.sqrt x) := by
  have hp : 0 < Real.sqrt x := by positivity
  have he := Real.log_le_sub_one_of_pos
    (show 0 < Real.sqrt (x+1) / Real.sqrt x by positivity)
  rw [Real.log_div (by positivity) hp.ne', Real.log_sqrt (by positivity),
    Real.log_sqrt hx.le] at he
  have hh := mul_le_mul_of_nonneg_right he hp.le
  rw [sub_mul _ 1, div_mul_cancel₀ _ hp.ne', one_mul] at hh
  linarith only [hh]

/-- Every prefix mass bound 2√N yields a logarithmically weighted mass
bound 4√N, by discrete summation by parts. -/
theorem log_mass (a : ℕ → ℝ) (ha : ∀ N : ℕ, (∑ i ∈ range N, a i) ≤ 2 * Real.sqrt N)
    (N : ℕ) : (∑ i ∈ range N, a i * (Real.log N - Real.log (i+1))) ≤ 4 * Real.sqrt N := by
  induction N with
  | zero => simp
  | succ N ih =>
    by_cases hN : N = 0
    · simp [hN]
    have hn : (0:ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero hN
    rw [sum_range_succ, Nat.cast_add_one, sub_self, mul_zero, add_zero]
    have hg := mul_le_mul_of_nonneg_right (ha N)
      (sub_nonneg.mpr (Real.log_le_log hn (by linarith : (N:ℝ) ≤ N+1)))
    calc
      _ = (∑ i ∈ range N, a i * (Real.log N - Real.log (i+1))) +
          (∑ i ∈ range N, a i) * (Real.log (N+1) - Real.log N) := by
            rw [sum_mul, ← sum_add_distrib]
            apply sum_congr rfl
            intro i _
            ring
      _ ≤ 4 * Real.sqrt N + 4 * (Real.sqrt (N+1) - Real.sqrt N) :=
        add_le_add ih (hg.trans (root_increment hn))
      _ = _ := by ring

private def massTerm (i : ℕ) : ℝ := ‖signedTerm archivedLatticeCoeff dottieSharpCenter i‖

theorem endpoint_mass :
    (∑ i ∈ range dottiePrefixEnd, massTerm i * (endpoint - Real.log (i+1))) ≤ 190000 := by
  have hA (N : ℕ) : (∑ i ∈ range N, massTerm i) ≤ 2 * Real.sqrt N := by
    have hs : dottieSharpCenter.re = 1/2 := by norm_num [dottieSharpCenter, Complex.mul_re]
    simp_rw [massTerm, signedTerm_norm hs]
    apply (archivedMomentMass_le_two_sqrt N).trans
    exact mul_le_mul_of_nonneg_left
      ((Real.le_sqrt (by positivity) (by positivity)).mpr
        (by exact_mod_cast Nat.sqrt_le' N)) (by norm_num)
  have hs : Real.sqrt dottiePrefixEnd ≤ 38000 :=
    (Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num [dottiePrefixEnd]⟩)
  have hm : (∑ i ∈ range dottiePrefixEnd, massTerm i) ≤ 76000 := archived_mass
  have hmu : 0 ≤ ∑ i ∈ range dottiePrefixEnd, massTerm i :=
    sum_nonneg fun _ _ ↦ norm_nonneg _
  have hl := mul_le_mul_of_nonneg_left terminal_log.2 hmu
  calc
    _ = (∑ i ∈ range dottiePrefixEnd, massTerm i *
          (Real.log (dottiePrefixEnd:ℝ) - Real.log (i+1))) +
        (∑ i ∈ range dottiePrefixEnd, massTerm i) *
          (endpoint - Real.log (dottiePrefixEnd:ℝ)) := by
      rw [sum_mul, ← sum_add_distrib]
      apply sum_congr rfl
      intro i _
      ring
    _ ≤ _ := by linarith only [hl, hs, hm, log_mass massTerm hA dottiePrefixEnd]

/-- Sharpen the original triangle estimate by using the Euclidean norm
of the displacement of the circle center. -/
theorem circle_offset {w : ℂ}
    (hw : w ∈ Metric.sphere (archivedRightCenter dottieHeight) (31/2048)) :
    ‖w-dottieSharpCenter‖ ≤ 1/32 := by
  have hc : archivedRightCenter dottieHeight - dottieSharpCenter = 1/64 - (1/512:ℂ)*Complex.I := by
    apply Complex.ext <;> norm_num [archivedRightCenter, dottieSharpCenter, Complex.mul_re, Complex.mul_im]
  have hr : ‖w-archivedRightCenter dottieHeight‖ = 31/2048 := by
    simpa only [dist_eq_norm] using Metric.mem_sphere.mp hw
  have hd : ‖archivedRightCenter dottieHeight - dottieSharpCenter‖ ≤ 33/2048 := by
    rw [hc, ← sq_le_sq₀ (norm_nonneg _) (by norm_num), Complex.sq_norm]
    norm_num [Complex.normSq_apply, Complex.mul_re, Complex.mul_im]
  rw [show w-dottieSharpCenter = (w-archivedRightCenter dottieHeight) +
    (archivedRightCenter dottieHeight-dottieSharpCenter) by ring]
  exact (norm_add_le _ _).trans (by linarith only [hr,hd])

private def anchorNodes : Finset ℝ := insert endpoint (nodes (53/5) 10)

private def anchoredShape : ℂ[X] :=
  shape (53/5) 10 * X - C (endpoint:ℂ) * shape (53/5) 10

private theorem shape_at_end : (shape (53/5) 10).eval (endpoint:ℂ) = 1 := by
  rw [shape_eval, show endpoint/(53/5) - 1 = 1 by norm_num [endpoint],
    T_eval_one, Complex.ofReal_one]

private theorem card_anchor : anchorNodes.card = 11 := by
  have h : endpoint ∉ nodes (53/5) 10 := by
    intro he
    have h0 := (node_spec (by norm_num) 10 he).2
    rw [shape_at_end] at h0
    exact one_ne_zero h0
  rw [anchorNodes, card_insert_of_notMem h, card_nodes (by norm_num)]

private theorem anchor_spec {x : ℝ} (hx : x ∈ anchorNodes) :
    x ∈ Set.Icc 0 endpoint ∧ anchoredShape.eval (x:ℂ) = 0 := by
  rcases mem_insert.mp hx with rfl|h
  · exact ⟨⟨endpoint_pos.le, le_rfl⟩, by simp [anchoredShape, shape_at_end]⟩
  obtain ⟨hi,hz⟩ := node_spec (by norm_num) 10 h
  exact ⟨hi, by simp [anchoredShape, hz]⟩

private theorem anchor_nonzero {x : ℝ} (hx : x ∉ anchorNodes) :
    anchoredShape.eval (x:ℂ) ≠ 0 := by
  rw [anchoredShape, eval_sub, eval_mul, eval_mul, eval_C, eval_X, mul_comm (endpoint:ℂ),
    ← mul_sub]
  apply mul_ne_zero
  · rw [shape_eval, Complex.ofReal_ne_zero]
    intro he
    apply hx
    apply mem_insert_of_mem
    refine mem_image.mpr ⟨x/(53/5)-1, ?_, ?_⟩
    · rw [Multiset.mem_toFinset, mem_roots (T_ne_zero ℝ ((10:ℕ):ℤ))]
      exact he
    · ring
  · apply sub_ne_zero.mpr
    intro h
    exact hx (mem_insert.mpr (Or.inl (Complex.ofReal_injective h)))

private theorem anchor_norm {x : ℝ} (hx : x ∈ Set.Icc 0 endpoint) :
    ‖anchoredShape.eval (x:ℂ)‖ ≤ endpoint-x := by
  rw [anchoredShape, eval_sub, eval_mul, eval_mul, eval_C, eval_X, mul_comm (endpoint:ℂ),
    ← mul_sub, norm_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonpos (sub_nonpos.mpr hx.2), neg_sub]
  apply mul_le_of_le_one_left (sub_nonneg.mpr hx.2)
  rw [shape_eval, Complex.norm_real, Real.norm_eq_abs]
  apply abs_eval_T_real_le_one
  unfold endpoint at hx
  exact abs_le.mpr ⟨by linarith only [hx.1], by linarith only [hx.2]⟩

private theorem anchor_top (x : ℂ) :
    (derivative^[11] anchoredShape).eval x =
      ((((11:ℕ).factorial:ℝ) * 2^9 / (53/5)^10 : ℝ):ℂ) := by
  have hd : (shape (53/5) 10).natDegree = 10 := by
    rw [shape, natDegree_comp, natDegree_sub_C, natDegree_C_mul_X _ (by norm_num),
      natDegree_T, Int.natAbs_natCast, mul_one]
  have hz := iterate_derivative_eq_zero (by omega : (shape (53/5) 10).natDegree < 11)
  rw [anchoredShape, iterate_derivative_sub, iterate_derivative_mul_X, iterate_derivative_C_mul,
    hz, zero_mul, zero_add, mul_zero, sub_zero, nsmul_eq_mul, eval_mul, eval_natCast,
    show (11-1:ℕ) = 10 from rfl, shape_top (by norm_num)]
  norm_num [Nat.factorial]

#print axioms log_mass
#print axioms endpoint_mass
#print axioms circle_offset

/-- The last node is the right endpoint. The first ten are the Chebyshev roots. -/
def elevenInterpolant (z : ℂ) : ℂ[X] :=
  Lagrange.interpolate anchorNodes Complex.ofReal (fun x : ℝ ↦ Complex.exp (z*x))

private theorem eleven_node (z : ℂ) {x : ℝ} (hx : x ∈ anchorNodes) :
    (elevenInterpolant z).eval (x:ℂ) = Complex.exp (z*x) :=
  Lagrange.eval_interpolate_at_node _ Complex.ofReal_injective.injOn hx

private theorem degree_eleven (z : ℂ) :
    (elevenInterpolant z).degree < ↑(11:ℕ) := by
  have hi : Set.InjOn Complex.ofReal anchorNodes := Complex.ofReal_injective.injOn
  simpa only [card_anchor, elevenInterpolant] using
    Lagrange.degree_interpolate_lt (fun x : ℝ ↦ Complex.exp (z*x)) hi

private theorem eleven_exp {z : ℂ} (hz : ‖z‖ ≤ 1/32) {t : ℝ} (ht : t ∈ Set.Icc 0 endpoint) :
    ‖Complex.exp (z*t)‖ ≤ 2 := by
  rw [Complex.norm_exp, ← Real.exp_log (by norm_num : (0:ℝ) < 2)]
  apply Real.exp_le_exp.mpr
  refine (Complex.re_le_norm _).trans ?_
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1]
  refine (mul_le_mul hz ht.2 ht.1 (by norm_num)).trans ?_
  unfold endpoint
  linarith only [Real.log_two_gt_d9]

private def errorConstant : ℝ :=
  ((1/32:ℝ)^11 * 2) / (((11:ℕ).factorial:ℝ) * 2^9 / (53/5)^10)

private theorem errorConstant_pos : 0 < errorConstant := by unfold errorConstant; positivity

theorem eleven_pointwise {z : ℂ} (hz : ‖z‖ ≤ 1/32) {x : ℝ} (hx : x ∈ Set.Icc 0 endpoint) :
    ‖Complex.exp (z*x) - (elevenInterpolant z).eval (x:ℂ)‖ ≤
      errorConstant * (endpoint-x) := by
  classical
  let p := elevenInterpolant z
  let q := anchoredShape
  let K := (Complex.exp (z*x) - p.eval (x:ℂ)) / q.eval (x:ℂ)
  by_cases hxn : x ∈ anchorNodes
  · rw [eleven_node z hxn, sub_self, norm_zero]
    exact mul_nonneg errorConstant_pos.le (sub_nonneg.mpr hx.2)
  have hval : Complex.exp (z*x) - p.eval (x:ℂ) = K * q.eval (x:ℂ) :=
    (div_mul_cancel₀ _ (anchor_nonzero hxn)).symm
  have hnodes : ∀ t ∈ insert x anchorNodes, t ∈ Set.Icc 0 endpoint ∧
      projected z p q K K 0 t = 0 := by
    intro t ht
    rcases mem_insert.mp ht with rfl|ht
    · exact ⟨hx, by simp only [projected, pow_zero, one_mul, Function.iterate_zero_apply,
        hval, sub_self, mul_zero, Complex.zero_re]⟩
    · obtain ⟨ht',hq⟩ := anchor_spec ht
      exact ⟨ht', by simp [projected, p, q, eleven_node z ht, hq]⟩
  have hn : 11 < (insert x anchorNodes).card := by
    rw [card_insert_of_notMem hxn, card_anchor]
    exact Nat.lt_succ_self _
  obtain ⟨t,ht,ht'⟩ := derivativeZero _ (projected_deriv z p q K K) hnodes hn
  have hp := iterate_derivative_eq_zero_of_degree_lt (degree_eleven z)
  change derivative^[11] p = 0 at hp
  have hq := anchor_top (t:ℂ)
  change (derivative^[11] q).eval (t:ℂ) = _ at hq
  simp only [projected, hp, eval_zero, sub_zero, hq] at ht'
  have hv : ‖z^11 * Complex.exp (z*t)‖ ≤ (1/32:ℝ)^11 * 2 := by
    rw [norm_mul, norm_pow]
    exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hz _) (eleven_exp hz ht)
      (norm_nonneg _) (by positivity)
  have hk : ‖K‖ ≤ errorConstant := projected_top (by positivity) hv ht'
  change ‖Complex.exp (z*x) - p.eval (x:ℂ)‖ ≤ _
  rw [hval, norm_mul]
  exact mul_le_mul hk (anchor_norm hx) (norm_nonneg _) errorConstant_pos.le

def elevenWeight (d : ℂ) (j : ℕ) : ℂ :=
  (-32)^j * (j.factorial * (elevenInterpolant (-d)).coeff j)

def elevenReading (d : ℂ) : ℂ := ∑ j ∈ range 11, inputMoment j * elevenWeight d j

private theorem eleven_reading_eq (a : ℕ → ℤ) (N : ℕ) (s d : ℂ) :
    (∑ j ∈ range 11, normalized a N s j * elevenWeight d j) =
      ∑ n ∈ range N, signedTerm a s n *
        (elevenInterpolant (-d)).eval ((Real.log (n+1):ℝ):ℂ) := by
  have hp : (elevenInterpolant (-d)).natDegree < 11 := by
    by_cases hz : elevenInterpolant (-d) = 0
    · rw [hz, natDegree_zero]; norm_num
    exact (natDegree_lt_iff_degree_lt hz).mpr (degree_eleven _)
  simp only [normalized, signedMoment, sum_div, sum_mul, eval_eq_sum_range' hp, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro n _
  apply sum_congr rfl
  intro j _
  have hf : (j.factorial:ℂ) ≠ 0 := by positivity
  have hz : ((32:ℂ)^j) ≠ 0 := by positivity
  have he : ∀ x : ℂ, (-x)^j * (-32:ℂ)^j = x^j * 32^j := by
    intro x
    rw [← mul_pow, neg_mul_neg, mul_pow]
  rw [elevenWeight, Complex.ofReal_neg]
  generalize signedTerm a s n = b
  generalize (elevenInterpolant (-d)).coeff j = c
  generalize ((Real.log (n+1):ℝ):ℂ) = x
  calc
    _ = b * ((-x)^j * (-32:ℂ)^j) / 32^j * c := by field_simp
    _ = _ := by rw [he]; field_simp

theorem archived_eleven {d : ℂ} (hd : ‖d‖ ≤ 1/32) :
    ‖signedDirichletPolynomial archivedLatticeCoeff dottiePrefixEnd (dottieSharpCenter+d) -
      elevenReading d‖ < 925/10^14 := by
  unfold elevenReading inputMoment
  rw [eleven_reading_eq, signedDirichletPolynomial, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans_lt ?_
  calc
    _ ≤ (∑ i ∈ range dottiePrefixEnd, massTerm i * (endpoint - Real.log (i+1))) *
          errorConstant := by
      rw [Finset.sum_mul]
      apply sum_le_sum
      intro n hn
      rw [signedTerm_shift, Complex.ofReal_neg, mul_neg, ← neg_mul, ← mul_sub, norm_mul]
      have hx := log_mem (h := 53/5) hn terminal_log.1
      have he := eleven_pointwise (z := -d) (by rwa [norm_neg]) hx
      exact (mul_le_mul_of_nonneg_left he (norm_nonneg _)).trans_eq
        (by unfold massTerm; ring)
    _ ≤ 190000 * errorConstant := mul_le_mul_of_nonneg_right endpoint_mass errorConstant_pos.le
    _ < _ := by norm_num [errorConstant, Nat.factorial]

#print axioms eleven_pointwise
#print axioms archived_eleven

private theorem eleven_coeff {z : ℂ} (hz : ‖z‖ ≤ 1/32) {j : ℕ} (hj : j ≤ 11) :
    ‖z^j - j.factorial * (elevenInterpolant z).coeff j‖ ≤
      ‖z‖^11 * 2 * endpoint^(11-j) := by
  let p := elevenInterpolant z
  let v := z^j - j.factorial * p.coeff j
  have h0 : (0:ℝ) ∈ Set.Icc 0 endpoint := ⟨le_rfl,endpoint_pos.le⟩
  have hs : ∀ t ∈ anchorNodes, t ∈ Set.Icc 0 endpoint ∧ projected z p 0 0 v 0 t = 0 := by
    intro t ht
    exact ⟨(anchor_spec ht).1, by simp [projected, p, eleven_node z ht]⟩
  have htop : ∀ t ∈ Set.Icc 0 endpoint, ‖projected z p 0 0 v 11 t‖ ≤ ‖v‖ * (‖z‖^11 * 2) := by
    intro t ht
    have hp := iterate_derivative_eq_zero_of_degree_lt (degree_eleven z)
    simp only [projected, p, hp, eval_zero, zero_mul, sub_zero, Real.norm_eq_abs]
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_mul, Complex.norm_conj, norm_mul, norm_pow]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (eleven_exp hz ht)
      (by positivity)) (norm_nonneg _)
  have he := propagatedBound _ (projected_deriv z p 0 0 v) endpoint_pos.le
    hs (by positivity) (by rw [card_anchor]) htop hj 0 h0
  have heq : projected z p 0 0 v j 0 = ‖v‖^2 := by
    rw [projected, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one, zero_mul, sub_zero,
      ← coeff_zero_eq_eval_zero, coeff_iterate_derivative, zero_add, Nat.descFactorial_self, nsmul_eq_mul]
    change (conj v * v).re = _
    rw [Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
  rw [heq, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)] at he
  change ‖v‖ ≤ _
  by_cases hv : v = 0
  · rw [hv, norm_zero]
    have := endpoint_pos
    positivity
  apply le_of_mul_le_mul_left _ (norm_pos_iff.mpr hv)
  rwa [← sq, ← mul_assoc]

theorem eleven_weight {d : ℂ} (hd : ‖d‖ ≤ 1/32) {j : ℕ} (hj : j < 11) :
    ‖elevenWeight d j‖ ≤ 3 := by
  let c := (j.factorial:ℂ) * (elevenInterpolant (-d)).coeff j
  have he := eleven_coeff (z := -d) (by rwa [norm_neg]) hj.le
  change ‖(-d)^j - c‖ ≤ _ at he
  rw [norm_neg] at he
  have h0 : 0 ≤ ‖d‖ := norm_nonneg _
  have hpow : ‖d‖^11 * endpoint^(11-j) ≤ ‖d‖^j := by
    have hb : (‖d‖*endpoint)^(11-j) ≤ 1 :=
      pow_le_one₀ (mul_nonneg h0 endpoint_pos.le) (by unfold endpoint; linarith only [hd])
    have hh := mul_le_mul_of_nonneg_left hb (pow_nonneg h0 j)
    rw [mul_one, mul_pow, ← mul_assoc, ← pow_add, Nat.add_sub_of_le hj.le] at hh
    exact hh
  have hc : ‖c‖ ≤ 3 * ‖d‖^j := by
    have ht := norm_sub_le ((-d)^j) ((-d)^j-c)
    rw [sub_sub_cancel, norm_pow, norm_neg] at ht
    rw [mul_right_comm] at he
    linarith only [ht, he, hpow]
  change ‖(-32:ℂ)^j * c‖ ≤ 3
  rw [norm_mul, norm_pow, norm_neg, Complex.norm_ofNat]
  calc
    _ ≤ (32:ℝ)^j * (3 * ‖d‖^j) := mul_le_mul_of_nonneg_left hc (by positivity)
    _ = 3 * (32*‖d‖)^j := by rw [mul_pow]; ring
    _ ≤ 3 := mul_le_of_le_one_right (by norm_num)
      (pow_le_one₀ (by positivity) (by linarith only [hd]))

end

/-- The checked twelve-slot operation with the last input hardwired to zero.
Only slots 0 through 10 are read. -/
def elevenDot (m w : ℕ → ℤ × ℤ) : ℤ × ℤ :=
  integerDot (fun j ↦ if j < 11 then m j else (0,0)) (fun j ↦ if j < 11 then w j else (0,0))

noncomputable section

theorem elevenDot_eq (m w : ℕ → ℤ × ℤ) :
    elevenDot m w = pack (∑ j ∈ range 11, decode (m j) * decode (w j)) := by
  rw [elevenDot, integerDot_eq, show 12 = 11+1 from rfl, sum_range_succ]
  have h0 : decode (0,0) = 0 := by apply Complex.ext <;> simp [decode]
  simp only [lt_self_iff_false, ite_false, h0, zero_mul, add_zero]
  apply congrArg pack
  apply sum_congr rfl
  intro j hj
  simp only [ite_eq_left (mem_range.mp hj)]

theorem integer_eleven {d : ℂ} (hd : ‖d‖ ≤ 1/32) (m w : ℕ → ℤ × ℤ)
    (hm : ∀ j < 11, ‖inputMoment j - decode (m j)‖ ≤ 2 / (scale:ℝ))
    (hw : ∀ j < 11, ‖elevenWeight d j - decode (w j)‖ ≤ 2 / (scale:ℝ)) :
    ‖signedDirichletPolynomial archivedLatticeCoeff dottiePrefixEnd (dottieSharpCenter+d) -
      decode (elevenDot m w)‖ < 935 / 10^14 := by
  let e := 2 / (scale:ℝ)
  let A := elevenReading d
  let B := ∑ j ∈ range 11, decode (m j) * decode (w j)
  have he : 0 ≤ e := div_nonneg (by norm_num) real_scale_pos.le
  have hr : ‖A - B‖ ≤ 11 * (e * 8 + (76000 + e) * e) := by
    unfold A B elevenReading
    rw [← sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _j ∈ range 11, (e * 8 + (76000 + e) * e) := by
        apply sum_le_sum
        intro j hj
        have hj' := mem_range.mp hj
        exact product_error he (hm j hj') (hw j hj') (archived_normalized j)
          ((eleven_weight hd hj').trans (by norm_num))
      _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]; norm_num
  rw [elevenDot_eq]
  refine (norm_sub_le_norm_sub_add_norm_sub _ A _).trans_lt ?_
  refine (add_lt_add_of_lt_of_le (archived_eleven hd)
    ((norm_sub_le_norm_sub_add_norm_sub A B _).trans (add_le_add hr (pack_error B)))).trans ?_
  norm_num [e, scale]

def roundedEleven (d : ℂ) : ℂ :=
  decode (elevenDot (fun j ↦ pack (inputMoment j)) (fun j ↦ pack (elevenWeight d j)))

theorem rounded_eleven_disk {w : ℂ} (hw : ‖w-dottieSharpCenter‖ ≤ 1/32) :
    ‖signedDirichletPolynomial archivedLatticeCoeff dottiePrefixEnd w -
      roundedEleven (w-dottieSharpCenter)‖ < 935 / 10^14 := by
  have he := integer_eleven hw (fun j ↦ pack (inputMoment j))
    (fun j ↦ pack (elevenWeight (w-dottieSharpCenter) j))
    (fun _ _ ↦ pack_error _) (fun _ _ ↦ pack_error _)
  rw [add_sub_cancel] at he
  exact he

def completedEleven (w : ℂ) : ℂ :=
  dottieSharpFactor w * roundedEleven (w-dottieSharpCenter) +
    conj (dottieSharpFactor (1-conj w) * roundedEleven ((1-conj w)-dottieSharpCenter))

theorem rounded_eleven_circle {w : ℂ}
    (hw : w ∈ Metric.sphere (archivedRightCenter dottieHeight) (31/2048)) :
    ‖dottieSharpPrefix w - completedEleven w‖ ≤
      (‖dottieSharpFactor w‖ + ‖dottieSharpFactor (1-conj w)‖) * (935 / 10^14) := by
  have hd := circle_offset hw
  have hd' : ‖(1-conj w)-dottieSharpCenter‖ ≤ 1/32 := by rwa [dottie_sharp_reflected_offset]
  rw [dottie_sharp_prefix_eq_completed_dirichlet, completedEleven, add_sub_add_comm, ← map_sub,
    ← mul_sub, ← mul_sub]
  refine (norm_add_le _ _).trans ?_
  rw [Complex.norm_conj, norm_mul, norm_mul, add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (rounded_eleven_disk hd).le (norm_nonneg _))
    (mul_le_mul_of_nonneg_left (rounded_eleven_disk hd').le (norm_nonneg _))

#print axioms eleven_weight
#print axioms elevenDot_eq
#print axioms integer_eleven
#print axioms rounded_eleven_disk
#print axioms rounded_eleven_circle

end
end QuarticModel.LiuMoments
