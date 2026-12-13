import Mathlib

namespace DottieCylinderBox

noncomputable section
open Complex MeasureTheory
open scoped Interval

/-- Cylinder amplitude at log cutoff v and ordinary spectral input w. -/
def slice (w : ℂ) (v : ℝ) : ℂ := Complex.exp (-w * (v : ℂ))

/-- Push a real-parameter branch tangent through the cylinder slice. -/
theorem slice_tangent {w : ℝ → ℂ} {b v : ℝ} {velocity : ℂ}
    (h : HasDerivAt w velocity b) :
    HasDerivAt (fun t => slice (w t) v) (slice (w b) v * (-velocity * (v : ℂ))) b := by
  exact (h.neg.mul_const (v : ℂ)).cexp

/-- A full prime box is log 2 units wide, with arbitrary signed coefficient. -/
theorem box_integral (w a : ℂ) (v : ℝ) (hw : w ≠ 0) :
    (∫ u in v..v + Real.log 2, a * slice w u) =
      a * slice w v * (1 - slice w (Real.log 2)) / w := by
  let F (z : ℂ) := -(a * Complex.exp (-w * z)) / w
  have hd (u : ℝ) : HasDerivAt (fun t : ℝ => F (t : ℂ)) (a * slice w u) u := by
    have h := (((((hasDerivAt_id (u : ℂ)).const_mul (-w)).cexp.const_mul a).neg).div_const w).comp_ofReal
    change HasDerivAt (fun t : ℝ => F (t : ℂ))
      (-(a * (slice w u * (-w * 1))) / w) u at h
    rwa [show -(a * (slice w u * (-w * 1))) / w = a * slice w u by
      field_simp] at h
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hd u)
    (by apply Continuous.intervalIntegrable; unfold slice; fun_prop)]
  simp only [F, slice, Complex.ofReal_add, mul_add, Complex.exp_add]
  ring

def dyadic (k : ℤ) : ℂ := (k : ℂ) * (2 * (Real.pi : ℂ) * I) / (Real.log 2 : ℝ)

theorem dyadic_return (k : ℤ) : slice (dyadic k) (Real.log 2) = 1 := by
  have hlog : (↑(Real.log 2) : ℂ) ≠ 0 := by exact_mod_cast (Real.log_pos (by norm_num : (1:ℝ) < 2)).ne'
  unfold slice dyadic
  rw [show -((k : ℂ) * (2 * (Real.pi : ℂ) * I) / ↑(Real.log 2)) * ↑(Real.log 2) =
    ((-k : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * I) by push_cast; field_simp]
  exact Complex.exp_int_mul_two_pi_mul_I _

theorem dyadic_ne_zero {k : ℤ} (hk : k ≠ 0) : dyadic k ≠ 0 := by
  unfold dyadic
  apply div_ne_zero
  · exact mul_ne_zero (by exact_mod_cast hk)
      (mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero)
  · exact_mod_cast (Real.log_pos (by norm_num : (1:ℝ) < 2)).ne'

theorem dyadic_box_zero {k : ℤ} (hk : k ≠ 0) (a : ℂ) (v : ℝ) :
    (∫ u in v..v + Real.log 2, a * slice (dyadic k) u) = 0 := by
  simp [box_integral _ _ _ (dyadic_ne_zero hk), dyadic_return]

#print axioms DottieCylinderBox.slice_tangent
#print axioms DottieCylinderBox.box_integral
#print axioms DottieCylinderBox.dyadic_return
#print axioms DottieCylinderBox.dyadic_box_zero

/-- At a nonzero return the slope of a weighted box transform recovers its
input spectrum up to the explicit factor log(2)/w. -/
theorem return_slope {spectrum : ℂ → ℂ} {w derivative : ℂ}
    (hs : HasDerivAt spectrum derivative w) (hw : w ≠ 0)
    (hr : slice w (Real.log 2) = 1) :
    HasDerivAt (fun z => (1 - slice z (Real.log 2)) / z * spectrum z)
      ((Real.log 2 : ℝ) / w * spectrum w) w := by
  let L : ℂ := ↑(Real.log 2)
  have he : HasDerivAt (fun z : ℂ => slice z (Real.log 2))
      (slice w (Real.log 2) * (-1 * L)) w := ((hasDerivAt_id w).neg.mul_const L).cexp
  have h := (((hasDerivAt_const w (1 : ℂ)).sub he).div (hasDerivAt_id w) hw).mul hs
  change HasDerivAt (fun z => (1 - slice z (Real.log 2)) / z * spectrum z)
    (((0 - slice w (Real.log 2) * (-1 * L)) * w - (1 - slice w (Real.log 2)) * 1) /
      w ^ 2 * spectrum w + ((1 - slice w (Real.log 2)) / w) * derivative) w at h
  rw [hr] at h
  convert h using 1
  dsimp [L]
  field_simp
  ring

#print axioms DottieCylinderBox.return_slope

open scoped BigOperators

/-- The phase circle identifies the two ends of a doubling. A half-open shell
keeps at most one representative of each phase. -/
theorem dyadic_phase_separates {l u v : ℝ}
    (hu : u ∈ Set.Ico l (l + Real.log 2)) (hv : v ∈ Set.Ico l (l + Real.log 2))
    (h : slice (dyadic 1) u = slice (dyadic 1) v) : u = v := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp h
  have hphase := congrArg Complex.im hk
  have hexp (t : ℝ) : -dyadic 1 * (t : ℂ) =
      ((-(2 * Real.pi * t) / Real.log 2 : ℝ) : ℂ) * I := by
    simp only [dyadic, Int.cast_one, one_mul, Complex.ofReal_div,
      Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_ofNat]
    ring
  rw [hexp, hexp, show (k : ℂ) * (2 * (Real.pi : ℂ) * I) =
    (((k : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * I by push_cast; ring] at hphase
  simp only [Complex.add_im, Complex.mul_I_im, Complex.ofReal_re] at hphase
  have ht : u = v - (k : ℝ) * Real.log 2 := by
    field_simp [hlog.ne'] at hphase
    linear_combination -hphase
  have hklo : (-1 : ℝ) < k := by
    by_contra! H
    linarith [mul_le_mul_of_nonneg_right H hlog.le, hu.2, hv.1]
  have hkhi : (k : ℝ) < 1 := by
    by_contra! H
    linarith [mul_le_mul_of_nonneg_right H hlog.le, hu.1, hv.2]
  have hz : k = 0 := by
    have hlo : (-1 : ℤ) < k := by exact_mod_cast hklo
    have hhi : k < (1 : ℤ) := by exact_mod_cast hkhi
    omega
  simpa [hz] using ht

theorem dyadic_slice_pow (k : ℕ) (v : ℝ) :
    slice (dyadic (k : ℤ)) v = slice (dyadic 1) v ^ k := by
  unfold slice
  rw [← Complex.exp_nat_mul]
  congr 1
  simp only [dyadic, Int.cast_natCast, Int.cast_one, one_mul]
  ring

/-- Finite signed spectrum on a fixed set of cutoff marks. -/
def spectrum {n : ℕ} (v : Fin n → ℝ) (a : Fin n → ℂ) (w : ℂ) : ℂ :=
  ∑ j, a j * slice w (v j)

/-- Exact slopes at the first n positive returns determine n coefficients
on distinct known log marks in a half-open doubling interval. -/
theorem weights_eq_of_return_slopes {n : ℕ} {v : Fin n → ℝ} {a b : Fin n → ℂ}
    (hv : Function.Injective v) {l : ℝ}
    (shell : ∀ j, v j ∈ Set.Ico l (l + Real.log 2))
    (h : ∀ k : Fin n,
      deriv (fun w => (1 - slice w (Real.log 2)) / w * spectrum v a w)
          (dyadic ((k.val + 1 : ℕ) : ℤ)) =
      deriv (fun w => (1 - slice w (Real.log 2)) / w * spectrum v b w)
          (dyadic ((k.val + 1 : ℕ) : ℤ))) : a = b := by
  let z := fun j : Fin n => slice (dyadic 1) (v j)
  have hz : Function.Injective z := fun i j hij =>
    hv (dyadic_phase_separates (shell i) (shell j) hij)
  have diff (c : Fin n → ℂ) (w : ℂ) : DifferentiableAt ℂ (spectrum v c) w := by
    unfold spectrum slice
    fun_prop
  have zero : (fun j => (a j - b j) * z j) = 0 := by
    apply Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero hz
    intro k
    let t := dyadic ((k.val + 1 : ℕ) : ℤ)
    have ht : t ≠ 0 := dyadic_ne_zero (by dsimp [t]; omega)
    have ha := (return_slope (diff a t).hasDerivAt ht (dyadic_return _)).deriv
    have hb := (return_slope (diff b t).hasDerivAt ht (dyadic_return _)).deriv
    have hk := h k
    change deriv (fun w => (1 - slice w (Real.log 2)) / w * spectrum v a w) t =
      deriv (fun w => (1 - slice w (Real.log 2)) / w * spectrum v b w) t at hk
    rw [ha, hb] at hk
    have hfactor : ((Real.log 2 : ℝ) : ℂ) / t ≠ 0 :=
      div_ne_zero (by exact_mod_cast (Real.log_pos (by norm_num : (1:ℝ) < 2)).ne') ht
    have he := mul_left_cancel₀ hfactor hk
    simp only [t, spectrum, dyadic_slice_pow] at he
    rw [← sub_eq_zero, ← Finset.sum_sub_distrib] at he
    convert he using 1
    apply Finset.sum_congr rfl
    intro j _
    rw [pow_succ]
    change (a j - b j) * (slice (dyadic 1) (v j)) * _ = _
    ring
  funext j
  have hj : (a j - b j) * z j = 0 := congrFun zero j
  exact sub_eq_zero.mp ((mul_eq_zero.mp hj).resolve_right (Complex.exp_ne_zero _))

#print axioms DottieCylinderBox.dyadic_ne_zero
#print axioms DottieCylinderBox.dyadic_phase_separates
#print axioms DottieCylinderBox.dyadic_slice_pow
#print axioms DottieCylinderBox.weights_eq_of_return_slopes

/-- A real projection through the center phase estimates the signed mass.
Its error is quadratic in the spread of the phase offsets. -/
theorem centered_projection_error {ι : Type*} (s : Finset ι) (a phase : ι → ℝ) :
    |(∑ j ∈ s, a j * Real.cos (phase j)) - ∑ j ∈ s, a j| ≤
      ∑ j ∈ s, |a j| * (phase j ^ 2 / 2) := by
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
  intro j _
  have hcos : |Real.cos (phase j) - 1| ≤ phase j ^ 2 / 2 := by
    rw [abs_of_nonpos (sub_nonpos.mpr (Real.cos_le_one _))]
    have hs : Real.sin (phase j / 2) ^ 2 ≤ (phase j / 2) ^ 2 :=
      sq_le_sq.mpr Real.abs_sin_le_abs
    have hc := Real.cos_two_mul (phase j / 2)
    rw [show 2 * (phase j / 2) = phase j by ring] at hc
    have htrig := Real.sin_sq_add_cos_sq (phase j / 2)
    linarith
  rw [← mul_sub_one, abs_mul]
  exact mul_le_mul_of_nonneg_left hcos (abs_nonneg _)

#print axioms DottieCylinderBox.centered_projection_error
end
end DottieCylinderBox
