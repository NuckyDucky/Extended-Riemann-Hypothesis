import DottieFrame

/-! Projection of an actual fixed pair to the complex plane. With a complex
left lift, the change in squared length after one ordinary update recovers
the missing squared radius. This works even outside the explicit family. -/
noncomputable section
namespace FieldTarget.Spire
open SuperZeta

def flatten (z : H × H) : ℂ × ℂ := (flat z.1, flat z.2)

theorem projection_defect {L : ℂ} {p q : H} (h : NormedSpace.exp (put L * q) = p) :
    Complex.normSq (Complex.exp (L * flat q)) - Complex.normSq (flat p) =
      p.imJ ^ 2 + p.imK ^ 2 := by
  have hn : Complex.normSq (Complex.exp (L * flat q)) = Quaternion.normSq p := by
    rw [← h,Quaternion.normSq_exp,← Real.exp_eq_exp_ℝ,Complex.normSq_eq_norm_sq,
        Complex.norm_exp]
    simp [flat,put]
  rw [hn]
  simp [Quaternion.normSq_def', Complex.normSq_apply,flat]
  ring

theorem projected_step {L : ℂ} {z : H × H} (h : step (put L) z = z) :
    let s := Reciprocal.step L (flatten z)
    Complex.normSq s.1 - Complex.normSq (flat z.1) = z.1.imJ^2 + z.1.imK^2 ∧
    Complex.normSq s.2 - Complex.normSq (flat z.2) = z.2.imJ^2 + z.2.imK^2 := by
  refine ⟨projection_defect (congrArg Prod.fst h),?_⟩
  have hq : NormedSpace.exp (put (-L) * z.1) = z.2 := by
    rw [map_neg]
    exact congrArg Prod.snd h
  exact projection_defect hq

theorem projected_fixed_iff {L : ℂ} {z : H × H} (h : step (put L) z = z) :
    Reciprocal.step L (flatten z) = flatten z ↔ plane z.1 ∧ plane z.2 := by
  constructor
  · intro e
    have ⟨hp,hq⟩ := projected_step h
    rw [e] at hp hq
    simp only [flatten,sub_self] at hp hq
    exact ⟨⟨by nlinarith,by nlinarith⟩,⟨by nlinarith,by nlinarith⟩⟩
  · rintro ⟨hp,hq⟩
    have embed (x : H) (hx : plane x) : put (flat x) = x := by
      apply Quaternion.ext <;> simp [put,flat,hx.1,hx.2]
    have left (v : ℂ) : flat (put v) = v := by rfl
    have a := restriction L (flat z.1) (flat z.2)
    rw [embed z.1 hp,embed z.2 hq,Prod.mk.eta,h] at a
    have b := congrArg flatten a
    simpa only [flatten,left,Prod.mk.eta] using b.symm

/-- At every member of a transverse circle the lost squared radius is the
squared length increase in the very first projected complex update. -/
theorem ring_readout {r : ℝ} (hr : r ∈ Set.Ioo (Real.pi/4) (Real.pi/2)) (b c : ℝ)
    (h : b^2 + c^2 = r^2 - (rise r)^2) :
    let z := point (level r) (rise r) b c
    let L := Complex.I * (level r : ℂ)
    let s := Reciprocal.step L (flatten z)
    s ≠ flatten z ∧ Complex.normSq s.1 - Complex.normSq (flat z.1) =
      (r^2 - (rise r)^2) / (level r)^2 := by
  have hp : 0 < r := by linarith [hr.1,Real.pi_pos]
  have hs := Real.sin_pos_of_pos_of_lt_pi hp (by linarith [hr.2,Real.pi_pos])
  have hy : 0 < level r := by unfold level; positivity
  have hw := fixed hr b c h
  rw [show param (level r) = put (Complex.I * (level r : ℂ)) by
    apply Quaternion.ext <;> simp [put,param]] at hw
  refine ⟨fun e => off_plane _ _ _ _ hy.ne' (h.symm ▸ radius_pos hr)
    ((projected_fixed_iff hw).mp e).1,?_⟩
  rw [(projected_step hw).1,← h]
  simp [point,first]
  ring

end FieldTarget.Spire
end

#print axioms FieldTarget.Spire.projection_defect
#print axioms FieldTarget.Spire.projected_step
#print axioms FieldTarget.Spire.projected_fixed_iff
#print axioms FieldTarget.Spire.ring_readout
