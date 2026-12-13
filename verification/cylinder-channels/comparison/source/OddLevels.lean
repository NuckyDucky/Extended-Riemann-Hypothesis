import OddConvergence

/-!
# Locating the actual pair relative to its reference double root

The positive level n+1 is compared with the cosine root π(n+1/2).
A uniform logarithmic height bound will let the differences converge
well beyond the original half-plane.
-/
namespace SuperZeta.RelativeSeries
open UnitSpectrum RootBounds QuartetRadius
noncomputable section

def position (n : ℕ) : ℝ := Real.pi * ((n:ℝ) + 1/2)
def node (n : ℕ) : ℂ := u (levelHeight n) ^ 2
def base (n : ℕ) : ℂ := Reference.eigenvalue n

theorem level_coordinates (n : ℕ) :
    (n:ℝ) + 1 ≤ position n ∧ position n ≤ x (levelHeight n) ∧
    x (levelHeight n) ≤ position n + Real.pi ∧ x (levelHeight n) ≤ 6*((n:ℝ)+1) := by
  have h := (levelHeight_spec n).2
  change 2 * (θ (levelHeight n) + x (levelHeight n)) - Real.pi =
    2 * Real.pi * (n+1) at h
  have hl : 0 ≤ θ (levelHeight n) := Real.arccos_nonneg _
  have hu : θ (levelHeight n) ≤ Real.pi := Real.arccos_le_pi _
  unfold position
  refine ⟨?_,by linarith,by linarith,?_⟩
  · nlinarith [Real.pi_gt_three, Nat.cast_nonneg (α:=ℝ) n]
  · nlinarith [Real.pi_lt_four, Nat.cast_nonneg (α:=ℝ) n]

private theorem sinh_bound {t : ℝ} (ht : 0 < t) (hx : 0 ≤ x t) :
    Real.sinh t ≤ x t + t := by
  have hs := Real.sinh_pos_iff.mpr ht
  have ha : 0 ≤ a t := div_nonneg ht.le hs.le
  have hb : a t ≤ 1 := (div_le_one hs).mpr (Real.self_le_sinh_iff.mpr ht.le)
  have hc : Real.sinh t * Real.cos (θ t) = -t := by
    rw [θ,Real.cos_arccos (by linarith) (by linarith),a]
    field_simp [hs.ne']
  have hg : Real.sinh t ≤ Real.cosh t := by
    rw [Real.sinh_eq,Real.cosh_eq]; linarith [Real.exp_pos (-t)]
  have hsin : 0 ≤ Real.sin (θ t) := by rw [θ,Real.sin_arccos]; positivity
  have hxs := mul_le_mul_of_nonneg_right hg hsin
  change _ ≤ x t at hxs
  have hxs2 := pow_le_pow_left₀ (mul_nonneg hs.le hsin) hxs 2
  have hcircle := congrArg (fun y : ℝ => Real.sinh t ^2 * y) (Real.sin_sq_add_cos_sq (θ t))
  have hcos2 := congrArg (fun y : ℝ => y^2) hc
  by_contra! hf
  nlinarith only [hxs2, hcircle, hcos2, mul_nonneg hx ht.le,
    mul_self_lt_mul_self (add_nonneg hx ht.le) hf]

theorem level_growth (n : ℕ) :
    levelHeight n ≤ 4*((n:ℝ)+1) ∧ Real.exp (levelHeight n) ≤ 21*((n:ℝ)+1) := by
  obtain ⟨hl,hx,_,hu⟩ := level_coordinates n
  have ht := (levelHeight_spec n).1
  have hn : 0 ≤ (n:ℝ) := Nat.cast_nonneg n
  have h4 : levelHeight n ≤ 4*((n:ℝ)+1) := by
    nlinarith [height_bound ht, sq_nonneg (levelHeight n-2)]
  have hs := sinh_bound ht (by linarith)
  rw [Real.sinh_eq] at hs
  exact ⟨h4, by linarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht.le)]⟩

theorem height_power (n : ℕ) {a : ℝ} (ha : 0 < a) :
    levelHeight n ≤ (21^a/a)*((n:ℝ)+1)^a := by
  have h := Real.rpow_le_rpow (Real.exp_pos _).le (level_growth n).2 ha.le
  rw [← Real.exp_mul,Real.mul_rpow (by norm_num : (0:ℝ) ≤ 21) (by positivity)] at h
  rw [div_mul_eq_mul_div,le_div_iff₀ ha]
  linarith [Real.add_one_le_exp (levelHeight n*a)]

theorem gap_bound (n : ℕ) {a : ℝ} (ha : 0 < a) :
    ‖node n - base n‖ ≤
      ((Real.pi + 21^a/a)*((n:ℝ)+1)^a) * (16*((n:ℝ)+1)) := by
  obtain ⟨hl,hx,hd,hu⟩ := level_coordinates n
  have ht := (levelHeight_spec n).1
  have hp : 0 ≤ position n := by linarith [Nat.cast_nonneg (α:=ℝ) n]
  have he : base n = (position n : ℂ)^2 := by
    simp [base, Reference.eigenvalue, position]
  rw [he,node,sq_sub_sq,norm_mul]
  rw [mul_comm ‖_ + _‖ ‖_ - _‖]
  refine mul_le_mul ?_ ?_ (norm_nonneg _) (by positivity)
  · apply (Complex.norm_le_abs_re_add_abs_im _).trans
    simp only [Complex.sub_re,Complex.sub_im,Complex.ofReal_re,Complex.ofReal_im,sub_zero,u]
    rw [abs_of_nonneg (sub_nonneg.mpr hx),abs_of_pos ht,add_mul]
    have hN : 1 ≤ (n:ℝ)+1 := by linarith [Nat.cast_nonneg (α:=ℝ) n]
    exact add_le_add (by nlinarith [Real.pi_pos,Real.one_le_rpow hN ha.le]) (height_power n ha)
  · apply (Complex.norm_le_abs_re_add_abs_im _).trans
    simp only [Complex.add_re,Complex.add_im,Complex.ofReal_re,Complex.ofReal_im,add_zero,u]
    rw [abs_of_nonneg (show 0 ≤ x (levelHeight n) + position n by linarith),abs_of_pos ht]
    linarith [(level_growth n).1]

theorem lower_real (n : ℕ) (hn : 3 ≤ n) :
    ((n:ℝ)+1)^2 / 2 ≤ (node n).re ∧ ((n:ℝ)+1)^2 / 2 ≤ (base n).re := by
  constructor
  · have h := squared_real_growth (n:=n+1) (by omega) (levelHeight_spec n).1
      (by simpa using (levelHeight_spec n).2)
    simpa only [Nat.cast_add,Nat.cast_one,node] using h
  · have h := pow_le_pow_left₀ (by positivity) (level_coordinates n).1 2
    change _ ≤ ((position n ^ 2 : ℝ) : ℂ).re
    rw [Complex.ofReal_re]
    linarith [sq_nonneg (position n)]

end
end SuperZeta.RelativeSeries

#print axioms SuperZeta.RelativeSeries.level_coordinates
#print axioms SuperZeta.RelativeSeries.level_growth
#print axioms SuperZeta.RelativeSeries.height_power
#print axioms SuperZeta.RelativeSeries.gap_bound
#print axioms SuperZeta.RelativeSeries.lower_real
