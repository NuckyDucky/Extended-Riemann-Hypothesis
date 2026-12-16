import DottieSlice
noncomputable section
namespace FieldTarget.Spire
open Real Set
theorem cross_orbit {L : H} {z w : H × H} (hz : step L z = z) (hw : step L w = w) :
    step L (z.1,w.2) = (w.1,z.2) := by
  have e := congrArg Prod.fst hw
  have g := congrArg Prod.snd hz
  exact Prod.ext e g

theorem cross_period {L : H} {z w : H × H} (hz : step L z = z) (hw : step L w = w)
    (hne : z ≠ w) : Function.minimalPeriod (step L) (z.1,w.2) = 2 := by
  have : Fact (Nat.Prime 2) := ⟨by decide⟩
  apply Function.minimalPeriod_eq_prime
  · change step L (step L (z.1,w.2)) = (z.1,w.2)
    rw [cross_orbit hz hw,cross_orbit hw hz]
  · intro h
    have he := (cross_orbit hz hw).symm.trans h
    have g := congrArg Prod.snd he
    have e := congrArg Prod.fst he
    exact hne (Prod.ext e.symm g)

theorem high_level (y M : ℝ) (hy : 0 < y) :
    ∃ r : ℝ, M < r ∧ 0 < r ∧ 0 < sin r ∧ level r = y ∧ 0 < r^2-rise r^2 := by
  obtain ⟨n,hn⟩ := exists_nat_gt (max (max M y) (8/y))
  have hn' : (n:ℝ) ≤ (n:ℝ)*(2*π) := le_mul_of_one_le_right (by positivity) (by linarith [pi_gt_three])
  let t := (n:ℝ)*(2*π)
  have ht : max (max M y) (8/y) < t := hn.trans_le hn'
  have h8 := (div_lt_iff₀ hy).mp (max_lt_iff.mp ht).2
  obtain ⟨hm,hy'⟩ := max_lt_iff.mp (max_lt_iff.mp ht).1
  let a := π/4 + t
  let b := π/2 + t
  have ha : 0 < a := by unfold a; linarith [pi_pos]
  have hsa : sin a = √2/2 := by rw [show a = π/4+n*(2*π) by rfl,sin_add_nat_mul_two_pi,sin_pi_div_four]
  have hs : 1/2 < sin a := by rw [hsa]; nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2),sqrt_nonneg 2]
  have hra : rise a = a := by
    have hc : cos a = sin a := by rw [hsa,show a = π/4+n*(2*π) by rfl,cos_add_nat_mul_two_pi,cos_pi_div_four]
    rw [rise,hc,div_mul_cancel₀ _ (by linarith)]
  have hlow : level a < y := by
    have he : (a/2)^2 ≤ Real.exp a := by
      have h : a/2 ≤ Real.exp (a/2) := by linarith [add_one_le_exp (a/2)]
      have h' := pow_le_pow_left₀ (by positivity) h 2
      rwa [sq (Real.exp _),← Real.exp_add,add_halves] at h'
    have he' : 2*a < y*Real.exp a := by
      have hh : 8 < a*y := by unfold a; linarith [mul_pos pi_pos hy]
      linarith [mul_lt_mul_of_pos_right hh ha,mul_le_mul_of_nonneg_left he hy.le]
    rw [level,hra,exp_neg,← div_eq_mul_inv,div_lt_iff₀ (exp_pos _),div_lt_iff₀ (by linarith : 0 < sin a)]
    linarith [mul_lt_mul_of_pos_left hs (mul_pos hy (exp_pos a))]
  have hhigh : y < level b := by
    have he : level b = b := by simp [level,rise,b,t,sin_add_nat_mul_two_pi,cos_add_nat_mul_two_pi]
    rw [he];unfold b;linarith [pi_pos]
  have hc : ContinuousOn level (Icc a b) := by
    intro x hx
    have h : 0 < sin (x-t) := Real.sin_pos_of_pos_of_lt_pi (by unfold a at *; linarith [hx.1,pi_pos])
      (by unfold b at *;linarith [hx.2,pi_pos])
    have ht' : sin (x-t) = sin x := by
      simp [t]
    rw [ht'] at h
    apply ContinuousAt.continuousWithinAt
    unfold level rise
    fun_prop (disch := exact h.ne')
  obtain ⟨r,hr,he⟩ := intermediate_value_Icc (show a ≤ b by unfold a b;linarith [pi_pos]) hc
    (show y ∈ Icc _ _ from ⟨hlow.le,hhigh.le⟩)
  have h1 : a < r := lt_of_le_of_ne hr.1 (by rintro rfl;exact hlow.ne he)
  have h2 : r < b := lt_of_le_of_ne hr.2 (by rintro rfl;exact hhigh.ne he.symm)
  have h3 : r-t ∈ Ioo (π/4) (π/2) := by unfold a at h1;unfold b at h2;constructor <;> linarith
  have hr' : 0 < r := ha.trans h1
  have hp : 0 < r-t := by linarith [h3.1,pi_pos]
  have hs' : sin r = sin (r-t) := by simp [t]
  have hx : cos r = cos (r-t) := by simp [t]
  have hsin := Real.sin_pos_of_pos_of_lt_pi hp (by linarith [pi_pos,h3.2])
  refine ⟨r,by unfold a at h1;linarith [pi_pos],hr',hs' ▸ hsin,he,?_⟩
  have H := radius_pos h3
  have hg : rise r * (r-t) = rise (r-t)*r := by unfold rise;rw [hs',hx];ring
  apply pos_of_mul_pos_right _ (sq_nonneg (r-t))
  have hg' := congrArg (fun z : ℝ => z^2) hg
  linarith [mul_pos H (sq_pos_of_pos hr')]

theorem far_circle (y M : ℝ) (hy : 0 < y) :
    ∃ r, M < r ∧ 0 < r^2-rise r^2 ∧
    ∀ b c : ℝ, b^2+c^2 = r^2-rise r^2 →
      let z := point y (rise r) b c
      step (param y) z = z ∧ ¬plane z.1 ∧ Quaternion.normSq (param y*z.2).im = r^2 := by
  obtain ⟨r,hM,hp,hs,he,hR⟩ := high_level y M hy
  refine ⟨r,hM,hR,?_⟩
  intro b c h z
  obtain ⟨hu,hv⟩ := crossed y (rise r) b c hy.ne'
  unfold z
  refine ⟨?_,off_plane _ _ _ _ hy.ne' (h.symm ▸ hR),?_⟩
  · rw [step,hu,hv,← he]
    apply Prod.ext
    · apply scale_exp r hp hs _ rfl
      simp [Quaternion.normSq_def',first]
      linarith
    · apply scale_exp r hp hs _ rfl
      simp [Quaternion.normSq_def',second]
      linarith
  · rw [hu]
    simp [Quaternion.normSq_def',first]
    linarith

theorem all_tilt (y j k M : ℝ) (hy : 0 < y) :
    let Y := √(y^2+j^2+k^2)
    let L := radial 0 y j k
    ∃ r u, M < r ∧ 0 < r^2-rise r^2 ∧
      Function.Injective (fun p : ℝ × ℝ => move u (point Y (rise r) p.1 p.2)) ∧
      ∀ b c : ℝ, b^2+c^2 = r^2-rise r^2 →
        let z := move u (point Y (rise r) b c)
        step L z = z ∧ ¬inSlice L z := by
  intro Y L
  have hp : 0 < Y := by unfold Y; positivity
  obtain ⟨u,hu,he⟩ := rotate_axis 0 y j k Y hy hp (Real.sq_sqrt (by positivity))
  obtain ⟨r,hr,hR,h⟩ := far_circle Y M hp
  refine ⟨r,u,hr,hR,(move_inj hu).comp (point_injective Y (rise r) hp.ne'),?_⟩
  intro b c hc z
  obtain ⟨hf,ho,_⟩ := h b c hc
  unfold z L
  rw [← move_step hu he, moved_slice hu he]
  exact ⟨congrArg (move u) hf,fun h' => ho ((plane_commute 0 Y hp _).mp h'.1)⟩

/-- Introduce whole additional turns into the imaginary part of each exponent. -/
def rewind (t : ℝ) (x : H) : H := ⟨t*x.re,x.imI,t*x.imJ,t*x.imK⟩

theorem rewind_exp (y : ℝ) (x : H) (r : ℝ) (hr : 0 < r)
    (h : Quaternion.normSq (param y*x).im = r^2) (n : ℕ) :
    NormedSpace.exp (param y*rewind ((r+n*(2*π))/r) x) = NormedSpace.exp (param y*x) := by
  let t := (r+n*(2*π))/r
  have hn : ‖(param y*x).im‖ = r := by
    rw [Quaternion.normSq_eq_norm_mul_self] at h
    nlinarith [norm_nonneg (param y*x).im]
  have hi : (param y*rewind t x).im = t • (param y*x).im := by
    apply Quaternion.ext <;> simp [param,rewind] <;> ring
  have he : (param y*rewind t x).re = (param y*x).re := by simp [param,rewind]
  have ht : 0 < t := by unfold t; positivity
  have hk : ‖(param y*rewind t x).im‖ = r+n*(2*π) := by
    rw [hi,norm_smul,Real.norm_of_nonneg ht.le,hn]
    exact div_mul_cancel₀ _ hr.ne'
  have hc : sin r / (r + n*(2*π)) * t = sin r / r := by
    unfold t
    have hp : 0 < r + n*(2*π) := by positivity
    field_simp
  change NormedSpace.exp (param y*rewind t x) = _
  rw [Quaternion.exp_eq,Quaternion.exp_eq,hk,hn,he,hi,cos_add_nat_mul_two_pi,
    sin_add_nat_mul_two_pi,smul_smul,hc]

theorem rewind_lands (y a b c r : ℝ) (hy : y ≠ 0) (hr : 0 < r)
    (he : b^2+c^2 = r^2-a^2) (m n : ℕ) :
    let z := point y a b c
    step (param y) (rewind ((r+m*(2*π))/r) z.1, rewind ((r+n*(2*π))/r) z.2) =
      step (param y) z := by
  intro z
  obtain ⟨hu,hv⟩ := crossed y a b c hy
  have hy' : -param y = param (-y) := by apply Quaternion.ext <;> simp [param]
  rw [hy'] at hv
  unfold step z
  rw [hy']
  apply Prod.ext
  · apply rewind_exp y _ r hr _ n
    rw [hu]
    simp [Quaternion.normSq_def',first]
    linarith
  · apply rewind_exp (-y) _ r hr _ m
    rw [hv]
    simp [Quaternion.normSq_def',second]
    linarith

end FieldTarget.Spire
end
#print axioms FieldTarget.Spire.high_level
#print axioms FieldTarget.Spire.cross_period
#print axioms FieldTarget.Spire.far_circle
#print axioms FieldTarget.Spire.all_tilt
#print axioms FieldTarget.Spire.rewind_lands
