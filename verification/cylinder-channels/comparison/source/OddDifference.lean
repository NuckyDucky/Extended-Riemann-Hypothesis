import OddLevels

/-!
# A summable estimate before adding the conjugate pair
-/
namespace SuperZeta.RelativeSeries
open UnitSpectrum RootBounds Filter Topology Set
open scoped ComplexConjugate
noncomputable section

def envelope (a B : ℝ) : ℝ :=
  B * (1 / 2 ^ (-a-1)) * Real.exp (Real.pi*B) * ((Real.pi + 21^a/a) * 16)

private theorem exponent_identity {N : ℝ} (h : 0 < N) (a B : ℝ) :
    B * ((N^2/2)^(-a-1) * Real.exp (Real.pi*B)) *
      (((Real.pi + 21^a/a)*N^a) * (16*N)) = envelope a B * N^(-a-1) := by
  have hpow : (N^2 : ℝ)^(-a-1) * N^a * N = N^(-a-1) := by
    rw [← Real.rpow_natCast_mul h.le,← Real.rpow_add h]
    simpa only [Real.rpow_one] using
      (show N^((2:ℕ)*(-a-1)+a) * N^(1:ℝ) = N^(-a-1) by
        rw [← Real.rpow_add h]
        congr 1
        push_cast
        ring)
  rw [Real.div_rpow (by positivity) (by norm_num)]
  unfold envelope
  conv_rhs => rw [← hpow]
  ring

private theorem derivative_bound {w s : ℂ} {A a B : ℝ} (hA : 1 ≤ A) (hw : A ≤ w.re)
    (ha : 0 < a) (hl : a ≤ s.re) (hb : ‖s‖ ≤ B) :
    ‖-s * w ^ (-s-1)‖ ≤ B * (A^(-a-1) * Real.exp (Real.pi*B)) := by
  have hnorm := hw.trans (Complex.re_le_norm w)
  rw [norm_mul,norm_neg]
  apply mul_le_mul hb _ (norm_nonneg _) ((norm_nonneg _).trans hb)
  apply (Complex.norm_cpow_le _ _).trans
  rw [div_eq_mul_inv,← Real.exp_neg,Complex.sub_re,Complex.neg_re,Complex.one_re,
      Complex.sub_im,Complex.neg_im,Complex.one_im,sub_zero,mul_neg,neg_neg]
  refine mul_le_mul ?_ (Real.exp_le_exp.mpr ?_) (by positivity) (by positivity)
  · exact (Real.rpow_le_rpow_of_exponent_le (hA.trans hnorm) (by linarith : -s.re-1 ≤ -a-1)).trans
      (Real.rpow_le_rpow_of_nonpos (by linarith) hnorm (by linarith))
  · apply (le_abs_self _).trans
    rw [abs_mul]
    exact mul_le_mul (Complex.abs_arg_le_pi _) ((Complex.abs_im_le_norm s).trans hb)
      (abs_nonneg _) Real.pi_pos.le

theorem one_gap {s z : ℂ} {n : ℕ} (hn : 3 ≤ n)
    (hz : ((n:ℝ)+1)^2 / 2 ≤ z.re) (hd : ‖z - base n‖ = ‖node n - base n‖)
    {a B : ℝ} (ha : 0 < a) (hl : a ≤ s.re) (hb : ‖s‖ ≤ B) :
    ‖z ^ (-s) - base n ^ (-s)‖ ≤ envelope a B * ((n:ℝ)+1)^(-a-1) := by
  let A := ((n:ℝ)+1)^2 / 2
  have hA : 1 ≤ A := by
    have hn' : 3 ≤ (n:ℝ) := by exact_mod_cast hn
    unfold A
    nlinarith
  have hc : Convex ℝ {w : ℂ | A ≤ w.re} := convex_halfSpace_ge Complex.reLm.isLinear A
  have hh : ∀ w ∈ {w : ℂ | A ≤ w.re}, HasDerivWithinAt (fun w : ℂ => w ^ (-s))
      (-s * w^(-s-1)) {w : ℂ | A ≤ w.re} w := by
    intro w hw
    change A ≤ w.re at hw
    exact (Complex.hasStrictDerivAt_cpow_const (Or.inl (show 0 < w.re by linarith))).hasDerivAt.hasDerivWithinAt
  have h := hc.norm_image_sub_le_of_norm_hasDerivWithin_le hh
    (fun _ hw => derivative_bound hA hw ha hl hb) (lower_real n hn).2 hz
  rw [hd] at h
  rw [← exponent_identity (by positivity)]
  have hB := (norm_nonneg s).trans hb
  exact h.trans (mul_le_mul_of_nonneg_left (gap_bound n ha) (by positivity))

/-- Group by the genuine quartet level. Both cosine references have
the same eigenvalue, including at the lowest level. -/
def residual (n : ℕ) (s : ℂ) : ℂ :=
  node n ^ (-s) + conj (node n) ^ (-s) - 2 * base n ^ (-s)

theorem residual_bound {s : ℂ} {n : ℕ} (hn : 3 ≤ n)
    {a B : ℝ} (ha : 0 < a) (hl : a ≤ s.re) (hb : ‖s‖ ≤ B) :
    ‖residual n s‖ ≤ 2 * envelope a B * ((n:ℝ)+1)^(-a-1) := by
  have h₁ := one_gap hn (lower_real n hn).1 rfl ha hl hb
  have hc : ‖conj (node n) - base n‖ = ‖node n - base n‖ := by
    unfold base
    rw [← Complex.conj_ofReal (Reference.eigenvalue n), ← map_sub,Complex.norm_conj,Complex.conj_ofReal]
  have h₂ := one_gap hn (z:=conj (node n)) (lower_real n hn).1 hc ha hl hb
  rw [residual,show ∀ a b c : ℂ, a + b - 2*c = (a - c) + (b - c) by intros; ring,
    mul_assoc, two_mul]
  exact (norm_add_le _ _).trans (add_le_add h₁ h₂)

theorem envelope_sum {a : ℝ} (ha : 0 < a) (B : ℝ) :
    Summable (fun n : ℕ => 2 * envelope a B * ((n:ℝ)+1)^(-a-1)) := by
  have h : Summable (fun n : ℕ => (n:ℝ)^(-a-1)) := Real.summable_nat_rpow.mpr (by linarith)
  simpa only [Function.comp_def,Nat.cast_succ] using
    (h.comp_injective Nat.succ_injective).mul_left (2 * envelope a B)

theorem summable_residual {s : ℂ} (hs : 0 < s.re) :
    Summable (fun n => residual n s) :=
  .of_norm_bounded_eventually_nat (envelope_sum hs ‖s‖)
    ((eventually_ge_atTop 3).mono fun _ hn => residual_bound hn hs le_rfl le_rfl)

end
end SuperZeta.RelativeSeries

#print axioms SuperZeta.RelativeSeries.one_gap
#print axioms SuperZeta.RelativeSeries.residual_bound
#print axioms SuperZeta.RelativeSeries.envelope_sum
#print axioms SuperZeta.RelativeSeries.summable_residual
