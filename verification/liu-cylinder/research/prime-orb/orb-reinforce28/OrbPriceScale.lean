module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Soft
public import OrbMean

/-!
## Unit changes in the Orb price

The original two compatibility statements are from OpenAI math,
Price/Scale, revision 0a7d702ba75db81ba09de7600adeefcd637588c1,
Apache-2.0. The geometry also handles reflections, negative scales and
changes of origin. A collapsed scale still records whether every
observation is bottom. This includes the empty alphabet.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped Classical

namespace OAI.NumberTheory.Transcendence.Tensor.Flat

theorem mean_identity (s : Finset Plane) :
    width s = PrimeOrb.Mean.value (stdGaussian Plane) (Real.sqrt (2 * Real.pi)) s := by
  rw [width,PrimeOrb.Mean.value]
  by_cases h : s.Nonempty
  · simp only [PrimeOrb.Mean.support,dite_eq_left h]
  · simp [PrimeOrb.Mean.support,h]

theorem affine (s : Finset Plane) (a : ℝ) (u : Plane ≃ₗᵢ[ℝ] Plane) (z : Plane) :
    width (s.image fun x => a • u x + z) = |a| * width s := by
  rw [mean_identity,mean_identity,PrimeOrb.Mean.affine]

theorem joint_width {s t : Finset Plane} (hs : s.Nonempty) (ht : t.Nonempty) :
    width (Finset.image₂ (· + ·) s t) = width s + width t := by
  rw [mean_identity,mean_identity,mean_identity,PrimeOrb.Mean.minkowski _ hs ht]

lemma width_image_smul (s : Finset Plane) {a : ℝ} (ha : 0 ≤ a) :
    width (s.image (a • ·)) = a * width s := by
  rw [mean_identity,mean_identity,PrimeOrb.Mean.dilate _ _ _ ha]

#print axioms affine
#print axioms joint_width
#print axioms width_image_smul
end OAI.NumberTheory.Transcendence.Tensor.Flat

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

namespace ScaleLaws

theorem nonzero_width {I : Type*} [Fintype I] {a w : ℝ} (ha : a ≠ 0)
    (hw : w ≠ 0) (c : I → WithBot ℝ) :
    scaleBot a (soft w c) = soft (a*w) (fun i => scaleBot a (c i)) := by
  apply scaleBot_injective (inv_ne_zero (mul_ne_zero ha hw))
  apply expBot_injective
  rw [expBot_soft (mul_ne_zero ha hw)]
  simp only [scaleBot_scaleBot,mul_inv_rev,inv_mul_cancel_right₀ ha,expBot_soft hw]

theorem saturated {x : WithBot ℝ} (h : x ≠ ⊥) : scaleBot 0 x = 0 := by
  induction x
  · exact (h rfl).elim
  · rw [scaleBot_coe,zero_mul]
    rfl

theorem zero_width {I : Type*} [Fintype I] {a : ℝ} (ha : 0 ≤ a)
    (c : I → WithBot ℝ) :
    scaleBot a (soft 0 c) = soft 0 (fun i => scaleBot a (c i)) := by
  rw [soft_zero,soft_zero]
  exact Finset.apply_sup_eq_sup_comp _ (scaleBot_mono ha).map_sup (scaleBot_bot a)

theorem closed {I : Type*} [Fintype I] {a : ℝ} (ha : 0 ≤ a)
    (w : ℝ) (c : I → WithBot ℝ) :
    scaleBot a (soft w c) = soft (a*w) (fun i => scaleBot a (c i)) := by
  by_cases hw : w = 0
  · subst w
    rw [mul_zero,zero_width ha]
  rcases ha.eq_or_lt with h|h
  · subst a
    rw [zero_mul,← zero_width le_rfl]
    by_cases hc : ∀ i, c i = ⊥
    · rw [soft_eq_bot.mpr hc,soft_eq_bot.mpr hc]
    · rw [saturated (mt soft_eq_bot.mp hc),saturated (mt soft_eq_bot.mp hc)]
  · exact nonzero_width h.ne' hw c

#print axioms nonzero_width
#print axioms closed
end ScaleLaws

lemma scaleBot_soft {I : Type*} [Fintype I] {a : ℝ} (ha : 0 < a)
    (w : ℝ) (c : I → WithBot ℝ) :
    scaleBot a (soft w c) = soft (a * w) (fun i => scaleBot a (c i)) :=
  ScaleLaws.closed ha.le w c

#print axioms scaleBot_soft
end OAI.NumberTheory.ExtendedRiemannHypothesis
