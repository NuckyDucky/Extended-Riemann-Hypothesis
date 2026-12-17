import LiuMomentAccumulation

/-! Split the original sharp cutoff at the reference cutoff. The seven
moments of the outer block are differences of ordinary moments at the same
center. Only the logarithmic interpolation interval changes. -/

open Finset Polynomial Polynomial.Chebyshev
open scoped ComplexConjugate
namespace QuarticModel.LiuMoments
noncomputable section

open DottieFixedIntervals
open private signedTerm signedTerm_shift from DottieSignedMoments
open private shape node_spec at_node projected projected_deriv propagatedBound
  from LiuMomentInterpolation
open private log_mem from LiuMomentCorrection
open private finite_error nearest_transfer from LiuMomentWeights

def referenceN : ℕ := 276824064

def referenceMoment (j : ℕ) : ℂ :=
  normalized archivedLatticeCoeff referenceN dottieSharpCenter j

def blockStart : ℝ := 97/5
def blockHalf : ℝ := 17/20

private theorem half_pos : 0 < blockHalf := by norm_num [blockHalf]

private theorem ref_le : referenceN ≤ dottiePrefixEnd := by
  norm_num [referenceN, dottiePrefixEnd]

theorem block_logs {i : ℕ} (hi : i ∈ Ico referenceN dottiePrefixEnd) :
    Real.log (i+1) - blockStart ∈ Set.Icc 0 (2*blockHalf) := by
  obtain ⟨h0,h1⟩ := mem_Ico.mp hi
  have hl : (2:ℝ)^28 ≤ i+1 := by
    exact_mod_cast (show 2^28 ≤ i+1 by unfold referenceN at h0; omega)
  have hu : (i:ℝ)+1 ≤ 2^28 * (3^3 / 5) := by
    have hiN : (i:ℝ)+1 ≤ dottiePrefixEnd := by exact_mod_cast h1
    exact hiN.trans (by norm_num [dottiePrefixEnd])
  have hh := Real.log_le_log (by positivity) hl
  have hh' := Real.log_le_log (by positivity) hu
  rw [Real.log_pow] at hh
  rw [Real.log_mul (by positivity) (by positivity), Real.log_div (by positivity) (by positivity),
    Real.log_pow, Real.log_pow] at hh'
  norm_num at hh hh'
  unfold blockStart blockHalf
  exact ⟨by linarith only [hh, Real.log_two_gt_d9],
    by linarith only [hh', Real.log_two_lt_d9, Real.log_three_lt_d9, Real.log_five_gt_d9]⟩

def blockPolynomial (d : ℂ) : ℂ[X] :=
  C (Complex.exp (-d * blockStart)) *
    (interpolant blockHalf 7 (-d)).comp (X - C (blockStart:ℂ))

private theorem block_degree (d : ℂ) :
    (blockPolynomial d).degree < ↑(7:ℕ) := by
  have he := degree_interpolant half_pos 7 (-d)
  have h : (interpolant blockHalf 7 (-d)).natDegree < 7 := by
    by_cases hz : interpolant blockHalf 7 (-d) = 0
    · rw [hz, natDegree_zero]; norm_num
    exact (natDegree_lt_iff_degree_lt hz).mpr he
  refine lt_of_le_of_lt degree_le_natDegree ?_
  rw [blockPolynomial, natDegree_C_mul (Complex.exp_ne_zero _), natDegree_comp, natDegree_sub_C,
    natDegree_X, mul_one]
  exact_mod_cast h

private theorem block_eval (d : ℂ) (x : ℝ) :
    (blockPolynomial d).eval (x:ℂ) = Complex.exp (-d*blockStart) *
      (interpolant blockHalf 7 (-d)).eval ((x-blockStart:ℝ):ℂ) := by
  rw [blockPolynomial, eval_mul, eval_C, eval_comp, eval_sub, eval_X, eval_C, Complex.ofReal_sub]

private theorem exp_translate (d : ℂ) (x : ℝ) :
    Complex.exp (-d*x) = Complex.exp (-d*blockStart) *
      Complex.exp (-d*((x-blockStart:ℝ):ℂ)) := by
  rw [← Complex.exp_add, Complex.ofReal_sub]
  congr 1
  ring

private theorem block_error {d : ℂ} (hd : ‖d‖ ≤ 67/2048)
    {x : ℝ} (hx : x - blockStart ∈ Set.Icc 0 (2*blockHalf)) :
    ‖Complex.exp (-d*x) - (blockPolynomial d).eval (x:ℂ)‖ ≤
      2054/1000 * (blockHalf*(67/2048))^7 / (2^6 * (7:ℕ).factorial) := by
  let A := ‖Complex.exp (-d*blockStart)‖
  have ha : 0 < A := norm_pos_iff.mpr (Complex.exp_ne_zero _)
  have hb : ∀ y ∈ Set.Icc (0:ℝ) (2*blockHalf), ‖Complex.exp (-d*y)‖ ≤ 2054/1000/A := by
    intro y hy
    have ht : y + blockStart ∈ Set.Icc (0:ℝ) (2*11) := by
      unfold blockStart
      unfold blockHalf at hy
      exact ⟨by linarith only [hy.1], by linarith only [hy.2]⟩
    have he := archived_exp hd _ ht
    rw [exp_translate, add_sub_cancel_right, norm_mul, mul_comm] at he
    exact (le_div_iff₀ ha).mpr he
  have he := interpolant_error half_pos 7 (-d) hb hx
  rw [norm_neg] at he
  rw [exp_translate, block_eval, ← mul_sub, norm_mul]
  refine (mul_le_mul_of_nonneg_left he ha.le).trans ?_
  calc
    _ = 2054/1000 * (blockHalf*‖d‖)^7 / (2^6 * (7:ℕ).factorial) := by
      norm_num
      field_simp
    _ ≤ _ := by unfold blockHalf; gcongr

private def blockNodes := (nodes blockHalf 7).image (fun y ↦ y + blockStart)
private def blockShape := (shape blockHalf 7).comp (X - C (blockStart:ℂ))

private theorem block_card : blockNodes.card = 7 := by
  rw [blockNodes, card_image_of_injOn, card_nodes half_pos]
  exact fun _ _ _ _ h ↦ add_right_cancel h

private theorem block_spec (d : ℂ) (x : ℝ) (hx : x ∈ blockNodes) :
    x ∈ Set.Icc 0 22 ∧ (blockPolynomial d).eval (x:ℂ) = Complex.exp (-d*x) ∧
      blockShape.eval (x:ℂ) = 0 := by
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
  obtain ⟨hi,h0⟩ := node_spec half_pos 7 hy
  refine ⟨?_, ?_, ?_⟩
  · unfold blockStart
    unfold blockHalf at hi
    exact ⟨by linarith only [hi.1], by linarith only [hi.2]⟩
  · rw [exp_translate, block_eval, add_sub_cancel_right, at_node _ _ _ hy]
  · rw [blockShape, eval_comp, eval_sub, eval_X, eval_C, Complex.ofReal_add, add_sub_cancel_right, h0]

def blockWeightTicks (d : ℂ) (j : ℕ) : ℤ × ℤ :=
  nearest (coefficientWeight (finitePolynomial (-d) blockShape) j)

theorem block_weight_ticks {d : ℂ} (hd : ‖d‖ ≤ 67/2048) {j : ℕ} (hj : j < 7) :
    ‖coefficientWeight (blockPolynomial d) j - decode (blockWeightTicks d j)‖ ≤
      2 / (scale:ℝ) := by
  apply nearest_transfer
  refine finite_error (z := -d) (q := blockShape) (by rwa [norm_neg]) block_card
    (by decide) (block_degree d) ?_ (block_spec d) hj
  have hh : (blockHalf:ℂ)⁻¹ ≠ 0 := inv_ne_zero (Complex.ofReal_ne_zero.mpr half_pos.ne')
  rw [blockShape, natDegree_comp, natDegree_sub_C, natDegree_X, mul_one, shape, natDegree_comp,
    natDegree_sub_C, natDegree_C_mul_X _ hh, natDegree_T, Int.natAbs_natCast, mul_one]

private theorem block_reading_eq (a : ℕ → ℤ) (N : ℕ) (s d : ℂ) :
    (∑ j ∈ range 7, normalized a N s j * coefficientWeight (blockPolynomial d) j) =
      ∑ n ∈ range N, signedTerm a s n *
        (blockPolynomial d).eval ((Real.log (n+1):ℝ):ℂ) := by
  have hp : (blockPolynomial d).natDegree < 7 := by
    by_cases hz : blockPolynomial d = 0
    · rw [hz, natDegree_zero]; norm_num
    exact (natDegree_lt_iff_degree_lt hz).mpr (block_degree _)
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
  rw [coefficientWeight, Complex.ofReal_neg]
  generalize signedTerm a s n = b
  generalize (blockPolynomial d).coeff j = c
  generalize ((Real.log (n+1):ℝ):ℂ) = x
  calc
    _ = b * ((-x)^j * (-32:ℂ)^j) / 32^j * c := by field_simp
    _ = _ := by rw [he]; field_simp

private theorem block_coeff {d : ℂ} (hd : ‖d‖ ≤ 67/2048) {j : ℕ} (hj : j ≤ 7) :
    ‖(-d)^j - j.factorial * (blockPolynomial d).coeff j‖ ≤
      ‖-d‖^7 * (2054/1000) * 22^(7-j) := by
  let p := blockPolynomial d
  let v := (-d)^j - j.factorial * p.coeff j
  have h0 : (0:ℝ) ∈ Set.Icc 0 22 := ⟨le_rfl,(by norm_num)⟩
  have hs : ∀ t ∈ blockNodes, t ∈ Set.Icc 0 22 ∧ projected (-d) p 0 0 v 0 t = 0 := by
    intro t ht
    exact ⟨(block_spec d t ht).1, by simp [projected, p, (block_spec d t ht).2.1]⟩
  have htop : ∀ t ∈ Set.Icc 0 22, ‖projected (-d) p 0 0 v 7 t‖ ≤ ‖v‖ * (‖-d‖^7 * (2054/1000)) := by
    intro t ht
    have hp := iterate_derivative_eq_zero_of_degree_lt (block_degree d)
    simp only [projected, p, hp, eval_zero, zero_mul, sub_zero, Real.norm_eq_abs]
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_mul, Complex.norm_conj, norm_mul, norm_pow]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (archived_exp hd t (by norm_num; exact ht))
      (by positivity)) (norm_nonneg _)
  have he := propagatedBound _ (projected_deriv (-d) p 0 0 v) (by norm_num)
    hs (by positivity) (by rw [block_card]) htop hj 0 h0
  have heq : projected (-d) p 0 0 v j 0 = ‖v‖^2 := by
    rw [projected, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one, zero_mul, sub_zero,
      ← coeff_zero_eq_eval_zero, coeff_iterate_derivative, zero_add, Nat.descFactorial_self, nsmul_eq_mul]
    change (conj v * v).re = _
    rw [Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
  rw [heq, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)] at he
  change ‖v‖ ≤ _
  by_cases hv : v = 0
  · rw [hv, norm_zero]
    positivity
  apply le_of_mul_le_mul_left _ (norm_pos_iff.mpr hv)
  rwa [← sq, ← mul_assoc]

theorem block_weight {d : ℂ} (hd : ‖d‖ ≤ 67/2048) {j : ℕ} (hj : j < 7) :
    ‖coefficientWeight (blockPolynomial d) j‖ ≤ 8 := by
  let c := (j.factorial:ℂ) * (blockPolynomial d).coeff j
  have he := block_coeff hd hj.le
  change ‖(-d)^j - c‖ ≤ _ at he
  rw [norm_neg] at he
  have h0 : 0 ≤ ‖d‖ := norm_nonneg _
  have hpow : ‖d‖^7 * (22:ℝ)^(7-j) ≤ ‖d‖^j := by
    have hb : (‖d‖*22)^(7-j) ≤ 1 :=
      pow_le_one₀ (by positivity) (by linarith only [hd])
    have hh := mul_le_mul_of_nonneg_left hb (pow_nonneg h0 j)
    rw [mul_one, mul_pow, ← mul_assoc, ← pow_add, Nat.add_sub_of_le hj.le] at hh
    exact hh
  have hc : ‖c‖ ≤ 4 * ‖d‖^j := by
    have ht := norm_sub_le ((-d)^j) ((-d)^j-c)
    rw [sub_sub_cancel, norm_pow, norm_neg] at ht
    rw [mul_right_comm] at he
    have he' := he.trans (mul_le_mul_of_nonneg_right hpow (by norm_num))
    linarith only [ht, he', pow_nonneg h0 j]
  change ‖(-32:ℂ)^j * c‖ ≤ 8
  rw [norm_mul, norm_pow, norm_neg, Complex.norm_ofNat]
  calc
    _ ≤ (32:ℝ)^j * (4 * ‖d‖^j) := mul_le_mul_of_nonneg_left hc (by positivity)
    _ = 4 * (32*‖d‖)^j := by rw [mul_pow]; ring
    _ ≤ 4 * (32*(67/2048):ℝ)^j := by gcongr
    _ ≤ 4 * (32*(67/2048):ℝ)^7 := by
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hj.le) (by norm_num)
    _ ≤ _ := by norm_num


private theorem ref_mass : (∑ i ∈ range referenceN, ‖signedTerm archivedLatticeCoeff
    dottieSharpCenter i‖) ≤ 76000 := by
  exact le_trans (sum_le_sum_of_subset_of_nonneg (range_mono ref_le)
    (fun _ _ _ ↦ norm_nonneg _)) archived_mass

private theorem ref_log : Real.log (referenceN:ℝ) ≤ 2*11 := by
  exact (Real.log_le_log (by norm_num [referenceN]) (by exact_mod_cast ref_le :
    (referenceN:ℝ) ≤ dottiePrefixEnd)).trans archived_log

theorem reference_normalized (j : ℕ) :
    ‖referenceMoment j‖ ≤ 76000 := by
  rw [referenceMoment, normalized, signedMoment, Finset.sum_div]
  refine (norm_sum_le _ _).trans (le_trans ?_ ref_mass)
  apply sum_le_sum
  intro n hn
  have ht := log_mem hn ref_log
  rw [norm_div, norm_div, norm_mul, norm_pow, norm_pow, Complex.norm_ofNat, Complex.ofReal_neg,
    norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1, Complex.norm_natCast]
  have hf : 1 ≤ (j.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos j
  rw [div_le_iff₀ (by positivity), div_le_iff₀ (by positivity)]
  refine le_trans ?_ (le_mul_of_one_le_right (by positivity) hf)
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ ht.1 (by linarith only [ht.2] : Real.log (n+1) ≤ 32) _) (norm_nonneg _)


def reusedReading (d : ℂ) : ℂ :=
  reading 11 12 archivedLatticeCoeff referenceN dottieSharpCenter d +
    ∑ j ∈ range 7, (inputMoment j - referenceMoment j) * coefficientWeight (blockPolynomial d) j

private theorem suffix_error {d : ℂ} (hd : ‖d‖ ≤ 67/2048) :
    ‖(signedDirichletPolynomial archivedLatticeCoeff dottiePrefixEnd (dottieSharpCenter+d) -
      signedDirichletPolynomial archivedLatticeCoeff referenceN (dottieSharpCenter+d)) -
      ∑ j ∈ range 7, (inputMoment j - referenceMoment j) * coefficientWeight (blockPolynomial d) j‖
        < 6223 / 10^15 := by
  unfold inputMoment referenceMoment
  simp only [sub_mul, sum_sub_distrib, block_reading_eq, signedDirichletPolynomial]
  rw [← sum_Ico_eq_sub _ ref_le, ← sum_Ico_eq_sub _ ref_le, ← Finset.sum_sub_distrib]
  let E := (2054/1000:ℝ) * (blockHalf*(67/2048))^7 / (2^6 * (7:ℕ).factorial)
  have hp : 0 ≤ E := by unfold E blockHalf; positivity
  have hm : (∑ i ∈ Ico referenceN dottiePrefixEnd,
      ‖signedTerm archivedLatticeCoeff dottieSharpCenter i‖) ≤ 76000 := by
    rw [sum_Ico_eq_sub _ ref_le]
    exact (sub_le_self _ (sum_nonneg (fun _ _ ↦ norm_nonneg _))).trans archived_mass
  refine (norm_sum_le _ _).trans_lt ?_
  calc
    _ ≤ (∑ i ∈ Ico referenceN dottiePrefixEnd,
        ‖signedTerm archivedLatticeCoeff dottieSharpCenter i‖) * E := by
      rw [Finset.sum_mul]
      apply sum_le_sum
      intro n hn
      rw [signedTerm_shift, Complex.ofReal_neg, mul_neg, ← neg_mul, ← mul_sub, norm_mul]
      exact mul_le_mul_of_nonneg_left (block_error hd (block_logs hn)) (norm_nonneg _)
    _ ≤ 76000 * E := mul_le_mul_of_nonneg_right hm hp
    _ < _ := by norm_num [E, blockHalf, Nat.factorial]

private theorem norm_split {A B X Y : ℂ} {a b : ℝ}
    (h : ‖A - X‖ < a) (g : ‖(B-A) - Y‖ < b) :
    ‖B - (X + Y)‖ < a+b := by
  rw [show B - (X+Y) = (A-X) + ((B-A)-Y) by ring]
  exact (norm_add_le _ _).trans_lt (add_lt_add h g)

theorem reused_interpolation {d : ℂ} (hd : ‖d‖ ≤ 67/2048) :
    ‖signedDirichletPolynomial archivedLatticeCoeff dottiePrefixEnd (dottieSharpCenter+d) -
      reusedReading d‖ < 6974 / 10^15 := by
  have hr := reading_error (by norm_num) (by norm_num : 0 < 12) ref_log ref_mass (archived_exp hd)
  have hp : ‖signedDirichletPolynomial archivedLatticeCoeff referenceN (dottieSharpCenter+d) -
      reading 11 12 archivedLatticeCoeff referenceN dottieSharpCenter d‖ < 751/10^15 := by
    refine hr.trans_lt ?_
    calc
      _ ≤ (76000:ℝ) * (2054/1000 * (11*(67/2048))^12 /
          (2^(12-1:ℕ) * (12:ℕ).factorial)) := by gcongr
      _ < _ := by norm_num [Nat.factorial]
  exact (norm_split hp (suffix_error hd)).trans_eq (by norm_num)

private def termCost : ℝ :=
  (2/2^47) * 8 + (152000 + 2/2^47) * (2 / (scale:ℝ))

private theorem reused_product {m w : ℤ × ℤ} {M W : ℂ}
    (hm : ‖M - decode m‖ ≤ 2/2^47) (hw : ‖W - decode w‖ ≤ 2/(scale:ℝ))
    (hM : ‖M‖ ≤ 152000) (hW : ‖W‖ ≤ 8) :
    ‖M*W - decode m * decode w‖ ≤ termCost := by
  have h : ‖decode m‖ ≤ 152000 + 2/2^47 := by
    have hh := norm_sub_le M (M-decode m)
    rw [sub_sub_cancel] at hh
    exact hh.trans (add_le_add hM hm)
  rw [show M*W - decode m * decode w =
      (M-decode m)*W + decode m*(W-decode w) by ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul]
  exact add_le_add (mul_le_mul hm hW (norm_nonneg _) (by positivity))
    (mul_le_mul h hw (norm_nonneg _) (by positivity))

end

open DottieFixedIntervals

/-- Integer dot products with a selectable number of input moments. -/
def reuseDot (k : ℕ) (m w : ℕ → ℤ × ℤ) : ℤ × ℤ :=
  ((∑ j ∈ range k, ((m j).1 * (w j).1 - (m j).2 * (w j).2)) / scale,
   (∑ j ∈ range k, ((m j).1 * (w j).2 + (m j).2 * (w j).1)) / scale)

def blockDifference (a b : ℕ → ℤ × ℤ) (j : ℕ) : ℤ × ℤ :=
  ((a j).1 - (b j).1, (a j).2 - (b j).2)

noncomputable section

open private divide_ticks from LiuMomentRounding

theorem reuseDot_eq (k : ℕ) (m w : ℕ → ℤ × ℤ) :
    reuseDot k m w = pack (∑ j ∈ range k, decode (m j) * decode (w j)) := by
  have h : (scale:ℝ) ≠ 0 := real_scale_pos.ne'
  apply Prod.ext
  · apply divide_ticks
    rw [Complex.re_sum, sum_mul, sum_mul, Int.cast_sum]
    apply sum_congr rfl
    intro i _
    simp only [Complex.mul_re, decode, Int.cast_sub, Int.cast_mul]
    field_simp
  · apply divide_ticks
    rw [Complex.im_sum, sum_mul, sum_mul, Int.cast_sum]
    apply sum_congr rfl
    intro i _
    simp only [Complex.mul_im, decode, Int.cast_add, Int.cast_mul]
    field_simp

private theorem reuse_sum {k : ℕ} {m w : ℕ → ℤ × ℤ} {M W : ℕ → ℂ}
    (hm : ∀ j < k, ‖M j - decode (m j)‖ ≤ 2/2^47)
    (hw : ∀ j < k, ‖W j - decode (w j)‖ ≤ 2/(scale:ℝ))
    (hM : ∀ j < k, ‖M j‖ ≤ 152000) (hW : ∀ j < k, ‖W j‖ ≤ 8) :
    ‖(∑ j ∈ range k, M j * W j) - decode (reuseDot k m w)‖ ≤
      k * termCost + 2 / (scale:ℝ) := by
  rw [reuseDot_eq]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (∑ j ∈ range k, decode (m j) * decode (w j)) _).trans
    (add_le_add ?_ (pack_error _))
  rw [← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _j ∈ range k, termCost := by
      apply sum_le_sum
      intro j hj
      have hj' := mem_range.mp hj
      exact reused_product (hm j hj') (hw j hj') (hM j hj') (hW j hj')
    _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]

private theorem sub_error {x y : ℂ} {a b : ℕ → ℤ × ℤ} {j : ℕ}
    (ha : ‖x - decode (a j)‖ ≤ 1/2^47) (hb : ‖y - decode (b j)‖ ≤ 1/2^47) :
    ‖(x-y) - decode (blockDifference a b j)‖ ≤ 2/2^47 := by
  have hd : decode (blockDifference a b j) = decode (a j) - decode (b j) := by
    apply Complex.ext <;> simp [decode, blockDifference, sub_div]
  rw [hd, sub_sub_sub_comm]
  exact (norm_sub_le _ _).trans ((add_le_add ha hb).trans_eq (by ring))

/-- The inputs are the 12 reference moments and only the first seven sharp
moments, all normalized by powers of 32 and expressed in units of 2^(-64). -/
def reuseValue (d : ℂ) (m r : ℕ → ℤ × ℤ) : ℂ :=
  decode (reuseDot 12 r (twelveWeightTicks d)) +
    decode (reuseDot 7 (blockDifference m r) (blockWeightTicks d))

theorem reuse_error {d : ℂ} (hd : ‖d‖ ≤ 67/2048) (m r : ℕ → ℤ × ℤ)
    (hm : ∀ j < 7, ‖inputMoment j - decode (m j)‖ ≤ 1/2^47)
    (hr : ∀ j < 12, ‖referenceMoment j - decode (r j)‖ ≤ 1/2^47) :
    ‖signedDirichletPolynomial archivedLatticeCoeff dottiePrefixEnd (dottieSharpCenter+d) -
      reuseValue d m r‖ < 95/10^13 := by
  have hp : ‖reading 11 12 archivedLatticeCoeff referenceN dottieSharpCenter d -
      decode (reuseDot 12 r (twelveWeightTicks d))‖ ≤ (12:ℝ)*termCost + 2/(scale:ℝ) := by
    simpa only [Nat.cast_ofNat, referenceMoment, reading] using
      (reuse_sum (k := 12) (M := referenceMoment) (W := weight 11 12 d) (m := r)
        (w := twelveWeightTicks d) (fun j hj ↦ (hr j hj).trans (by norm_num))
        (fun _ hj ↦ twelve_weight_ticks hd hj)
        (fun j _ ↦ (reference_normalized j).trans (by norm_num)) (fun _ hj ↦ archived_weight hd hj))
  have hs := reuse_sum (k := 7) (M := fun j ↦ inputMoment j - referenceMoment j)
    (W := coefficientWeight (blockPolynomial d)) (m := blockDifference m r)
    (w := blockWeightTicks d)
    (fun j hj ↦ sub_error (hm j hj) (hr j (by omega)))
    (fun _ hj ↦ block_weight_ticks hd hj)
    (fun j _ ↦ (norm_sub_le _ _).trans
      ((add_le_add (archived_normalized j) (reference_normalized j)).trans (by norm_num)))
    (fun _ hj ↦ block_weight hd hj)
  refine (norm_sub_le_norm_sub_add_norm_sub _ (reusedReading d) _).trans_lt ?_
  have hsum : ‖reusedReading d - reuseValue d m r‖ ≤
      (12*termCost + 2/(scale:ℝ)) + (7*termCost + 2/(scale:ℝ)) := by
    rw [reusedReading, reuseValue, add_sub_add_comm]
    norm_num only [Nat.cast_ofNat] at hs
    exact (norm_add_le _ _).trans (add_le_add hp hs)
  exact (add_lt_add_of_lt_of_le (reused_interpolation hd) hsum).trans (by norm_num [termCost, scale])

/-- A box enclosing both endpoint choices cannot force the 10^(-11) target
at d = 0 from its coordinates alone. The endpoints below are the actual
real ticks at j = 0 in fixedSharpInput. This varies the interval data only. -/
theorem sharp_zero_width (x : ℝ) :
    1 / 10^11 < |11387620083147453589 / (scale:ℝ) - x| ∨
    1 / 10^11 < |11387656976635601010 / (scale:ℝ) - x| := by
  by_contra! h
  obtain ⟨ha,hb⟩ := h
  unfold scale at ha hb
  norm_num at ha hb
  linarith only [(abs_le.mp ha).1, (abs_le.mp hb).2]

/-- A sufficient coordinate test allowing 65,536 ticks on either side
of either component. The tick scale is still 2^64. -/
theorem reuse_enclosure {z : ℂ} {p : ℤ × ℤ}
    (hr : |z.re * (scale:ℝ) - p.1| ≤ 65536)
    (hi : |z.im * (scale:ℝ) - p.2| ≤ 65536) :
    ‖z-decode p‖ ≤ 1/2^47 := by
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  simp only [Complex.sub_re, Complex.sub_im, decode]
  rw [← mul_div_cancel_right₀ z.re real_scale_pos.ne',
    ← mul_div_cancel_right₀ z.im real_scale_pos.ne', ← sub_div, ← sub_div,
    abs_div, abs_div, ← add_div, abs_of_pos real_scale_pos]
  exact (div_le_div_of_nonneg_right (add_le_add hr hi) real_scale_pos.le).trans_eq
    (by norm_num [scale])

/-- Per-term collection may use one tick per coordinate at 79 fractional
bits. The pairs are expressed in the existing 96-bit units, so one such
tick occupies 131,072 fine ticks. The final rounding is included here. -/
theorem reuse_accumulate {n : ℕ} (hn : n ≤ dottiePrefixEnd)
    (x : ℕ → ℂ) (f : ℕ → ℤ × ℤ)
    (hf : ∀ i < n, ‖x i - fineDecode (f i)‖ ≤ 2 / (2^79:ℝ)) :
    ‖(∑ i ∈ range n, x i) - decode (accumulate n f)‖ ≤ 1 / (2^47:ℝ) := by
  have h : ‖(∑ i ∈ range n, x i) - ∑ i ∈ range n, fineDecode (f i)‖ ≤
      dottiePrefixEnd * (2 / (2^79:ℝ)) := by
    rw [← sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _i ∈ range n, (2 / (2^79:ℝ)) := sum_le_sum (fun i hi ↦ hf i (mem_range.mp hi))
      _ = n * (2 / (2^79:ℝ)) := by rw [sum_const, card_range, nsmul_eq_mul]
      _ ≤ _ := by gcongr
  rw [accumulate_eq]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (∑ i ∈ range n, fineDecode (f i)) _).trans ?_
  exact (add_le_add h (nearest_error _)).trans (by norm_num [scale, dottiePrefixEnd])


end

/-- Candidate unpadded intervals in the original, unnormalized tick units.
Containment is an additional input, never inferred by shrinking a valid box. -/
def unpadded (j : ℕ) (i : Interval) : Interval :=
  let p := (scale * 32^j + 999999) / 1000000
  ⟨i.lo + p, i.hi - p⟩

def centerTick (j : ℕ) (i : Interval) : ℤ :=
  (i.lo + i.hi + 32^j) / (2*32^j)

def centerTicks (b : ℕ → Rect) (j : ℕ) : ℤ × ℤ :=
  (centerTick j (b j).re, centerTick j (b j).im)

noncomputable section

/-- A one-tick core supporting a particular normalized complex input. -/
def Core (j : ℕ) (b : Rect) (z : ℂ) : Prop :=
  let r := unpadded j b.re
  let i := unpadded j b.im
  r.hi - r.lo ≤ 1 ∧ i.hi - i.lo ≤ 1 ∧
    r.Contains (z.re * 32^j) ∧ i.Contains (z.im * 32^j)

private theorem center_error {j : ℕ} {i : Interval} {x : ℝ}
    (hw : (unpadded j i).hi - (unpadded j i).lo ≤ 1)
    (hx : (unpadded j i).Contains (x*32^j)) :
    |x*(scale:ℝ) - centerTick j i| ≤ 1 := by
  let D : ℤ := 32^j
  let t : ℤ := i.lo + i.hi + D
  have hd : 0 < 2*D := by unfold D; positivity
  have hp : (1:ℝ) ≤ 32^j := one_le_pow₀ (by norm_num)
  have hq₁ : (centerTick j i : ℝ) * (2 * 32^j) ≤ (i.lo:ℝ) + i.hi + 32^j := by
    exact_mod_cast Int.ediv_mul_le t hd.ne'
  have hq₂ : (i.lo:ℝ) + i.hi + 32^j - 2 * 32^j < (centerTick j i : ℝ) * (2 * 32^j) := by
    exact_mod_cast Int.lt_ediv_mul t hd
  have hw' : ((unpadded j i).hi:ℝ) - (unpadded j i).lo ≤ 1 := by exact_mod_cast hw
  have he : ((unpadded j i).hi:ℝ) + (unpadded j i).lo = (i.lo:ℝ) + i.hi := by
    simp only [unpadded, Int.cast_sub, Int.cast_add]
    ring
  obtain ⟨hl,hu⟩ := hx
  apply abs_le.mpr
  constructor
  · apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ) < 32^j)
    linarith only [hl,he,hw',hq₁,hp]
  · apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ) < 32^j)
    linarith only [hu,he,hw',hq₂,hp]

theorem core_ticks {j : ℕ} {b : ℕ → Rect} {z : ℂ} (h : Core j (b j) z) :
    ‖z - decode (centerTicks b j)‖ ≤ 2 / (scale:ℝ) := by
  obtain ⟨rw',iw',hr,hi⟩ := h
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  simp only [Complex.sub_re, Complex.sub_im, decode, centerTicks]
  rw [← mul_div_cancel_right₀ z.re real_scale_pos.ne',
    ← mul_div_cancel_right₀ z.im real_scale_pos.ne', ← sub_div, ← sub_div,
    abs_div, abs_div, ← add_div, abs_of_pos real_scale_pos]
  exact div_le_div_of_nonneg_right
    ((add_le_add (center_error rw' hr) (center_error iw' hi)).trans (by norm_num)) real_scale_pos.le

theorem core_eleven {d : ℂ} (hd : ‖d‖ ≤ 1/32) (b : ℕ → Rect)
    (hb : ∀ j < 11, Core j (b j) (inputMoment j)) :
    ‖signedDirichletPolynomial archivedLatticeCoeff dottiePrefixEnd (dottieSharpCenter+d) -
      decode (elevenDot (centerTicks b) (elevenWeightTicks d))‖ < 935 / 10^14 :=
  finite_eleven hd _ (fun j hj ↦ core_ticks (hb j hj))

theorem core_reuse {d : ℂ} (hd : ‖d‖ ≤ 67/2048) (b : ℕ → Rect) (r : ℕ → ℤ × ℤ)
    (hb : ∀ j < 7, Core j (b j) (inputMoment j))
    (hr : ∀ j < 12, ‖referenceMoment j - decode (r j)‖ ≤ 1/2^47) :
    ‖signedDirichletPolynomial archivedLatticeCoeff dottiePrefixEnd (dottieSharpCenter+d) -
      reuseValue d (centerTicks b) r‖ < 95/10^13 :=
  reuse_error hd _ _ (fun j hj ↦ (core_ticks (b := b) (hb j hj)).trans (by norm_num [scale])) hr

#print axioms core_eleven
#print axioms core_reuse
#print axioms block_logs
#print axioms block_weight_ticks
#print axioms reused_interpolation
#print axioms reuse_error
#print axioms sharp_zero_width
#print axioms reuse_enclosure
#print axioms reuse_accumulate

end
end QuarticModel.LiuMoments
