import DottieCircle

/-! Use the local angle t in each half wave of the sine, with r = t + nπ. -/
noncomputable section
namespace FieldTarget.Spire.Lobes
open Real Set SuperZeta.Dottie

def angle (n : ℕ) (t : ℝ) : ℝ := t + n * π
def lift (n : ℕ) (t : ℝ) := angle n t / sin t * cos t
def value (n : ℕ) (t : ℝ) := angle n t / sin t * exp (-lift n t)
def dir (n : ℕ) : ℝ := (-1)^n

theorem dir_sq (n : ℕ) : dir n ^ 2 = 1 := by
  rw [dir,← pow_mul,Nat.mul_comm,pow_mul]
  norm_num

theorem angle_pos (n : ℕ) {t : ℝ} (h : 0 < t) : 0 < angle n t := by
  unfold angle
  positivity

theorem angle_lt {i j : ℕ} (hij : i < j) {s t : ℝ}
    (hs : s ∈ Ioo (π/4) (π/2)) (ht : t ∈ Ioo (π/4) (π/2)) :
    angle i s < angle j t := by
  have h : (i : ℝ) + 1 ≤ j := by exact_mod_cast hij
  unfold angle
  nlinarith [pi_pos,hs.2,ht.1]

theorem bottom {r : ℝ} (hr : 15/4 ≤ r) :
    r / (√2 / 2) * exp (-r) < exp (-1) := by
  have hp : 0 < r := by linarith
  have hs : 2/3 < √2/2 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2), Real.sqrt_nonneg 2]
  have hc : r / (√2 / 2) < 3*r/2 := by
    rw [div_lt_iff₀ (by positivity : (0:ℝ) < √2 / 2)]
    nlinarith
  have hh : (r+1)/2 ≤ exp ((r-1)/2) := by
    linarith [Real.add_one_le_exp ((r-1)/2)]
  have hg : 3*r/2 < exp (r-1) := by
    rw [show r-1 = (r-1)/2 + (r-1)/2 by ring,Real.exp_add]
    nlinarith [Real.exp_pos ((r-1)/2)]
  rw [Real.exp_neg,← div_eq_mul_inv,div_lt_iff₀ (Real.exp_pos _),← Real.exp_add,
    show -1+r = r-1 by ring]
  exact hc.trans hg

theorem angle_exists_each {d : ℝ} (hd : d ∈ Ioo 0 (π/2)) (he : d = cos d) (n : ℕ) :
    ∃ t ∈ Ioo (π/4) (π/2), value n t = height d := by
  have ha : value n (π/4) < height d := by
    by_cases hn : n = 0
    · subst n
      simpa [value,lift,angle,level,rise] using fold_above hd he
    have hn1 : (1:ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
    have hr : 15/4 ≤ angle n (π/4) := by
      unfold angle
      nlinarith [Real.pi_gt_three]
    have hs : lift n (π/4) = angle n (π/4) := by
      rw [lift,Real.sin_pi_div_four,Real.cos_pi_div_four,div_mul_cancel₀ _ (by positivity)]
    rw [value,hs,Real.sin_pi_div_four,(dottie_fixed_multiplier hd he).2.2]
    exact (bottom hr).trans_le (Real.exp_le_exp.mpr (neg_le_neg (Real.sin_le_one _)))
  have hb : height d < value n (π/2) := by
    have hs := Real.sin_pos_of_pos_of_lt_pi hd.1 (by linarith [hd.2,pi_pos])
    have h := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hs)
    rw [(dottie_fixed_multiplier hd he).2.2]
    simp only [value,lift,Real.cos_pi_div_two,Real.sin_pi_div_two,div_one,mul_zero,
      neg_zero,Real.exp_zero,mul_one,angle]
    linarith [Real.pi_gt_three,show 0 ≤ (n:ℝ)*π by positivity]
  have hc : ContinuousOn (value n) (Icc (π/4) (π/2)) := by
    intro t ht
    have hs := Real.sin_pos_of_pos_of_lt_pi (show 0 < t by linarith [ht.1,pi_pos])
      (by linarith [ht.2,pi_pos])
    apply ContinuousAt.continuousWithinAt
    unfold value lift angle
    fun_prop (disch := exact hs.ne')
  obtain ⟨t,ht,hy⟩ := intermediate_value_Icc (show π/4 ≤ π/2 by linarith [pi_pos]) hc
    (show height d ∈ Icc _ _ from ⟨ha.le,hb.le⟩)
  refine ⟨t,⟨lt_of_le_of_ne ht.1 ?_,lt_of_le_of_ne ht.2 ?_⟩,hy⟩
  · rintro rfl
    exact ha.ne hy
  · rintro rfl
    exact hb.ne hy.symm
theorem width (n : ℕ) {t : ℝ} (ht : t ∈ Ioo (π/4) (π/2)) :
    0 < angle n t ^ 2 - lift n t ^ 2 := by
  have hp : 0 < t := by linarith [ht.1,pi_pos]
  have hs := Real.sin_pos_of_pos_of_lt_pi hp (by linarith [ht.2,pi_pos])
  have hc : 0 < cos t := Real.cos_pos_of_mem_Ioo ⟨by linarith [pi_pos],ht.2⟩
  have ha := Real.cos_lt_cos_of_nonneg_of_le_pi_div_two (by positivity) ht.2.le ht.1
  have hb := Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [pi_pos]) ht.2.le ht.1
  rw [Real.cos_pi_div_four] at ha
  rw [Real.sin_pi_div_four] at hb
  have hr := angle_pos n hp
  have h : lift n t < angle n t := by
    rw [lift,div_mul_eq_mul_div,div_lt_iff₀ hs]
    exact mul_lt_mul_of_pos_left (ha.trans hb) hr
  have h0 : 0 < lift n t := by unfold lift; positivity
  nlinarith



#print axioms angle_exists_each
#print axioms width
end FieldTarget.Spire.Lobes
