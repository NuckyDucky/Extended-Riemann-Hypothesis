import Radial31

noncomputable section
namespace SuperZeta.Radial31
open Set MellinFilter31 QuartetShiftContinuation
open scoped Topology

theorem curve_continuous {t : ℝ} (ht : 0 < t) : ContinuousAt RootBounds.u t := by
  have ha : ContinuousAt QuartetRadius.a t :=
    continuousAt_id.div Real.continuous_sinh.continuousAt (Real.sinh_pos_iff.mpr ht).ne'
  have hθ : ContinuousAt QuartetRadius.θ t := Real.continuous_arccos.continuousAt.comp ha.neg
  have hx : ContinuousAt RootBounds.x t := Real.continuous_cosh.continuousAt.mul
    (Real.continuous_sin.continuousAt.comp hθ)
  have h : RootBounds.u = fun y => (RootBounds.x y : ℂ) + (y : ℂ) * Complex.I := by
    funext y
    apply Complex.ext <;> simp [RootBounds.u]
  rw [h]
  exact (Complex.continuous_ofReal.continuousAt.comp hx).add
    (Complex.continuous_ofReal.continuousAt.mul continuousAt_const)

theorem radius_continuous : ContinuousOn poleRadius (Ici (9/5 : ℝ)) := by
  intro t ht
  have hp : 0 < t := lt_of_lt_of_le (by norm_num : (0:ℝ) < 9/5) ht
  have hu : RootBounds.u t ∈ Complex.slitPlane := Or.inl (x_positive hp)
  have ha := (Complex.continuousAt_arg hu).comp (curve_continuous hp)
  exact (Real.continuous_exp.continuousAt.comp
    (continuousAt_const.mul ha)).continuousWithinAt

theorem inverse_continuous :
    ContinuousOn recoverHeight (poleRadius '' Ici (9/5 : ℝ)) := by
  let e := StrictMonoOn.orderIso poleRadius (Ici (9/5 : ℝ)) radius_increasing
  letI : OrdConnected (poleRadius '' Ici (9/5 : ℝ)) :=
    (isPreconnected_Ici.image poleRadius radius_continuous).ordConnected
  rw [continuousOn_iff_continuous_domRestrict]
  have he : (poleRadius '' Ici (9/5 : ℝ)).domRestrict recoverHeight =
      fun R => (e.symm R : ℝ) := by
    funext R
    have ht : poleRadius (e.symm R) = R.val := congrArg Subtype.val (e.apply_symm_apply R)
    change recoverHeight R.val = _
    rw [← ht, recover_height (e.symm R).property]
  rw [he]
  exact continuous_subtype_val.comp e.symm.continuous

theorem decode_continuous :
    ContinuousOn decode (poleRadius '' Ici (9/5 : ℝ)) := by
  intro R hR
  have ht : 9/5 ≤ recoverHeight R := Function.invFunOn_mem hR
  exact (curve_continuous (by linarith : 0 < recoverHeight R)).comp_continuousWithinAt
    (inverse_continuous R hR)

end SuperZeta.Radial31

#print axioms SuperZeta.Radial31.curve_continuous
#print axioms SuperZeta.Radial31.radius_continuous
#print axioms SuperZeta.Radial31.inverse_continuous
#print axioms SuperZeta.Radial31.decode_continuous
