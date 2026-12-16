import LiuPaintTransfer

/-! Real time, complex positions. The logarithmic rate of a finite separation
uses the difference of velocities. The archived interval bounds are separate
numerical inputs. These results give the calculus used to interpret them. -/
noncomputable section
namespace FieldTarget.PaintBlock.Motion.Turn
open Complex Set Filter Topology
open scoped ComplexConjugate

/-- The radial and angular parts of a velocity relative to a nonzero gap. -/
def radial (d v : ℂ) := (conj d * v).re
def spin (d v : ℂ) := (conj d * v).im

theorem sq_change {d : ℝ → ℂ} {v : ℂ} {t : ℝ} (h : HasDerivAt d v t) :
    HasDerivAt (fun u => ‖d u‖^2) (2 * radial (d t) v) t := by
  have hd := h.norm_sq
  rw [real_inner_eq_re_inner ℂ,RCLike.inner_apply'] at hd
  exact hd

theorem log_change {p q : ℝ → ℂ} {u v : ℂ} {t : ℝ}
    (hp : HasDerivAt p u t) (hq : HasDerivAt q v t) (hne : q t ≠ p t) :
    HasDerivAt (fun a => Real.log ‖q a - p a‖) ((v-u)/(q t-p t)).re t := by
  have hn := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have h := (sq_change (hq.fun_sub hp)).log (pow_ne_zero 2 hn.ne')
  simp only [Real.log_pow, Nat.cast_ofNat] at h
  have hh := h.div_const 2
  have e : (fun a => 2 * Real.log ‖q a - p a‖ / 2) =
      (fun a => Real.log ‖q a - p a‖) := by funext a; ring
  rw [e] at hh
  refine hh.congr_deriv ?_
  rw [radial, Complex.sq_norm, Complex.div_re,Complex.mul_re,conj_re,conj_im]
  ring

theorem pure_turn {d v : ℂ} (hd : d ≠ 0) (hv : v ≠ 0) (hr : radial d v = 0) :
    spin d v ≠ 0 := by
  intro hs
  exact (mul_ne_zero (by simpa using hd : conj d ≠ 0) hv) (Complex.ext hr hs)

/-- When a moving point has velocity -H_b/(180 H_w), the derivative of
that velocity splits into the change of numerator and of sensitivity. -/
theorem velocity_split {A B : ℂ → ℂ} {a b z : ℂ}
    (ha : HasDerivAt A a z) (hb : HasDerivAt B b z) (hne : A z ≠ 0) :
    HasDerivAt (fun w => -B w / (180 * A w))
      (-b / (180 * A z) + B z * a / (180 * (A z)^2)) z := by
  have hv := hb.neg.div (ha.const_mul 180) (mul_ne_zero (by norm_num) hne)
  refine hv.congr_deriv ?_
  simp only [Pi.neg_apply]
  field_simp
  ring

/-- The continuously changing gap rate crosses zero exactly once under
the signs used around the maximum in the original atlas. -/
theorem peak {g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hc : ContinuousOn g (Icc a b))
    (hfall : ∀ t ∈ Ioo a b, deriv g t < 0) (ha : 0 < g a) (hb : g b < 0) :
    ∃ t ∈ Ioo a b, g t = 0 ∧
      (∀ s ∈ Ico a t, 0 < g s) ∧ (∀ s ∈ Ioc t b, g s < 0) := by
  have hanti : StrictAntiOn g (Icc a b) :=
    strictAntiOn_of_deriv_neg (convex_Icc _ _) hc (by rwa [interior_Icc])
  obtain ⟨t,ht,hz⟩ := intermediate_value_Ioo' hab hc (show (0 : ℝ) ∈ Ioo (g b) (g a) from ⟨hb,ha⟩)
  have ht' := Ioo_subset_Icc_self ht
  refine ⟨t,ht,hz,?_,?_⟩
  · intro s hs
    rw [← hz]
    exact hanti ⟨hs.1,(hs.2.trans ht.2).le⟩ ht' hs.2
  · intro s hs
    rw [← hz]
    exact hanti ht' ⟨(ht.1.trans hs.1).le,hs.2⟩ hs.1

end FieldTarget.PaintBlock.Motion.Turn
end
#print axioms FieldTarget.PaintBlock.Motion.Turn.log_change
#print axioms FieldTarget.PaintBlock.Motion.Turn.peak
