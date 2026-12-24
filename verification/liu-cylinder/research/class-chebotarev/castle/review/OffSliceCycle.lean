import GreenQuatGuardPair

/-!
# Reviewer file: an off-slice return forces the slice stretch above one

For `L` in the slice `span(1,i)` and the paired map `P ↦ exp(L·exp(−L·P))`, the perpendicular
coordinate `ω = (imJ, imK)` obeys `‖ω(exp(cX))‖ = |κ(cX)|·‖c‖·‖ω(X)‖` exactly, and `|κ(q)| < ‖exp q‖`
whenever `Im q ≠ 0`.  So any state that is off the slice and whose `‖ω‖` returns after one paired step
(a fixed point, or a fixed point up to a turn about `i`, such as Nick's `live_points` circle) has
`‖L‖²·‖Q'‖·‖P''‖ > 1`: the slice-conformal stretch along it exceeds one, while the transverse
stretch is exactly one.  (Together with `det D exp(Y) = e^{4 Re Y}·sinc²‖Im Y‖`, checked numerically
in `det_check.py`, this makes every off-slice relative cycle unstable; that step is not in Lean.)
-/

noncomputable section
namespace ClassChebotarev.CastleReview
open Quaternion

def Slice (q : ℍ) : Prop := q.imJ = 0 ∧ q.imK = 0
def kappa (q : ℍ) : ℝ := Real.exp q.re * Real.sinc ‖q.im‖
def omega (q : ℍ) : ℂ := ⟨q.imJ, q.imK⟩
def ell (L : ℍ) : ℂ := ⟨L.re, L.imI⟩

theorem exp_im_scale (q : ℍ) : (NormedSpace.exp q).im = kappa q • q.im := by
  rw [im_exp, kappa, ← Real.exp_eq_exp_ℝ]
  by_cases h : q.im = 0
  · simp [h]
  · have hn : ‖q.im‖ ≠ 0 := norm_ne_zero_iff.mpr h
    rw [Real.sinc_of_ne_zero hn]

theorem exp_imJ (q : ℍ) : (NormedSpace.exp q).imJ = kappa q * q.imJ := by
  have := congrArg QuaternionAlgebra.imJ (exp_im_scale q)
  simpa using this

theorem exp_imK (q : ℍ) : (NormedSpace.exp q).imK = kappa q * q.imK := by
  have := congrArg QuaternionAlgebra.imK (exp_im_scale q)
  simpa using this

theorem norm_exp_eq (q : ℍ) : ‖NormedSpace.exp q‖ = Real.exp q.re := by
  rw [norm_exp, ← Real.exp_eq_exp_ℝ, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]

/-- `|sinc x| < 1` away from `0`. -/
theorem abs_sinc_lt_one {x : ℝ} (hx : x ≠ 0) : |Real.sinc x| < 1 := by
  rw [Real.sinc_of_ne_zero hx, abs_div]
  have hpos : 0 < |x| := abs_pos.mpr hx
  rw [div_lt_one hpos]
  exact Real.abs_sin_lt_abs hx

/-- **Strict transverse loss.** Off the real axis, `|κ q| < ‖exp q‖`. -/
theorem kappa_lt_norm_exp (q : ℍ) (h : q.im ≠ 0) : |kappa q| < ‖NormedSpace.exp q‖ := by
  rw [norm_exp_eq, kappa, abs_mul, abs_of_pos (Real.exp_pos _)]
  have hn : ‖q.im‖ ≠ 0 := norm_ne_zero_iff.mpr h
  exact mul_lt_of_lt_one_right (Real.exp_pos _) (abs_sinc_lt_one hn)

/-- One exact step (same statement as the castle's `omega_step` and Nick's `normal_exp`+`normal_left`). -/
theorem omega_step (L Q : ℍ) (hL : Slice L) :
    omega (NormedSpace.exp (L * Q)) = (kappa (L * Q) : ℂ) * (ell L * omega Q) := by
  obtain ⟨l1, l2⟩ := hL
  apply Complex.ext
  · simp only [omega, ell, exp_imJ, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.mul_im, zero_mul, sub_zero]
    simp [l1, l2]
  · simp only [omega, ell, exp_imK, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.mul_im, zero_mul, add_zero]
    simp [l1, l2]

/-- The perpendicular part of `L * Q` is `ℓ(L)·ω(Q)`. -/
theorem omega_mul (L Q : ℍ) (hL : Slice L) : omega (L * Q) = ell L * omega Q := by
  obtain ⟨l1, l2⟩ := hL
  apply Complex.ext <;> simp [omega, ell, l1, l2] <;> ring

theorem im_ne_zero_of_omega {q : ℍ} (h : omega q ≠ 0) : q.im ≠ 0 := by
  intro hq
  apply h
  have hj : q.imJ = 0 := by simpa using congrArg QuaternionAlgebra.imJ hq
  have hk : q.imK = 0 := by simpa using congrArg QuaternionAlgebra.imK hq
  apply Complex.ext <;> simp [omega, hj, hk]

theorem slice_neg {L : ℍ} (hL : Slice L) : Slice (-L) := ⟨by simp [hL.1], by simp [hL.2]⟩

/-- **An off-slice paired return forces slice stretch above one.**
If `ω(P) ≠ 0`, `ℓ(L) ≠ 0`, and after one paired step `‖ω‖` comes back (fixed point, or fixed up to a
turn about `i`), then `‖ℓ L‖²·‖Q'‖·‖P''‖ > 1`, where `Q' = exp(−L P)` and `P'' = exp(L Q')`.
At an attracting slice cycle the same product is `|λ∥| < 1`. -/
theorem offslice_return_stretch (L P : ℍ) (hL : Slice L) (hl : ell L ≠ 0) (hP : omega P ≠ 0)
    (hret : ‖omega (NormedSpace.exp (L * NormedSpace.exp (-L * P)))‖ = ‖omega P‖) :
    1 < ‖ell L‖ ^ 2 * ‖NormedSpace.exp (-L * P)‖ *
      ‖NormedSpace.exp (L * NormedSpace.exp (-L * P))‖ := by
  set Q' := NormedSpace.exp (-L * P) with hQ'
  set P'' := NormedSpace.exp (L * Q') with hP''
  have hellneg : ell (-L) = -ell L := by apply Complex.ext <;> simp [ell]
  have s1 : omega Q' = (kappa (-L * P) : ℂ) * (-ell L * omega P) := by
    rw [hQ', omega_step (-L) P (slice_neg hL), hellneg]
  have s2 : omega P'' = (kappa (L * Q') : ℂ) * (ell L * omega Q') := omega_step L Q' hL
  have n1 : ‖omega Q'‖ = |kappa (-L * P)| * (‖ell L‖ * ‖omega P‖) := by
    rw [s1, norm_mul, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs]
  have n2 : ‖omega P''‖ = |kappa (L * Q')| * (‖ell L‖ * ‖omega Q'‖) := by
    rw [s2, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have hPn : 0 < ‖omega P‖ := norm_pos_iff.mpr hP
  have hln : 0 < ‖ell L‖ := norm_pos_iff.mpr hl
  -- the transverse product is exactly one
  have prod1 : |kappa (L * Q')| * |kappa (-L * P)| * ‖ell L‖ ^ 2 = 1 := by
    have e : ‖omega P‖ * (|kappa (L * Q')| * |kappa (-L * P)| * ‖ell L‖ ^ 2) = ‖omega P‖ * 1 := by
      rw [mul_one]; nth_rewrite 2 [← hret]; rw [n2, n1]; ring
    exact mul_left_cancel₀ hPn.ne' e
  -- both half-steps are genuinely off the real axis
  have k1 : kappa (-L * P) ≠ 0 := by
    intro h; rw [h, abs_zero] at prod1; simp at prod1
  have hQ'om : omega Q' ≠ 0 := by
    rw [s1]
    exact mul_ne_zero (by exact_mod_cast k1) (mul_ne_zero (neg_ne_zero.mpr hl) hP)
  have im1 : (-L * P).im ≠ 0 := by
    apply im_ne_zero_of_omega
    rw [omega_mul (-L) P (slice_neg hL), hellneg]
    exact mul_ne_zero (neg_ne_zero.mpr hl) hP
  have im2 : (L * Q').im ≠ 0 := by
    apply im_ne_zero_of_omega
    rw [omega_mul L Q' hL]
    exact mul_ne_zero hl hQ'om
  have a1 := kappa_lt_norm_exp (-L * P) im1
  have a2 := kappa_lt_norm_exp (L * Q') im2
  have l2 : 0 < ‖ell L‖ ^ 2 := by positivity
  have b1 : 0 ≤ |kappa (-L * P)| := abs_nonneg _
  have b2 : 0 ≤ |kappa (L * Q')| := abs_nonneg _
  calc (1 : ℝ) = |kappa (L * Q')| * |kappa (-L * P)| * ‖ell L‖ ^ 2 := prod1.symm
    _ < ‖P''‖ * ‖Q'‖ * ‖ell L‖ ^ 2 := by
        apply mul_lt_mul_of_pos_right _ l2
        exact mul_lt_mul'' a2 a1 b2 b1
    _ = ‖ell L‖ ^ 2 * ‖Q'‖ * ‖P''‖ := by ring

end ClassChebotarev.CastleReview
end

#print axioms ClassChebotarev.CastleReview.kappa_lt_norm_exp
#print axioms ClassChebotarev.CastleReview.offslice_return_stretch
