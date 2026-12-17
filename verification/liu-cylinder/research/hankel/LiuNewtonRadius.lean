import LiuNewtonDisk
import Mathlib.Analysis.Normed.Module.Ball.Pointwise

/-! The available radius for a fixed centre and the quantifier needed
to reach every point in the open half-plane. -/
noncomputable section
namespace FieldTarget.Newton
open Complex Metric Set Filter Topology

variable {F : ℂ → ℂ} {a R R' : ℝ} {q : ℕ → ℝ}

theorem expand_closed (hF : Continuous F) (hR : 0 < R)
    (hn : ∀ s ∈ closedBall (a:ℂ) R, F s ≠ 0) :
    ∃ T : ℝ, R < T ∧ ∀ s ∈ ball (a:ℂ) T, F s ≠ 0 := by
  have ho : IsOpen {s : ℂ | F s ≠ 0} := isOpen_ne_fun hF continuous_const
  obtain ⟨δ,hδ,h⟩ := (isCompact_closedBall (a:ℂ) R).exists_thickening_subset_open ho
    (show closedBall (a:ℂ) R ⊆ {s : ℂ | F s ≠ 0} from hn)
  rw [thickening_closedBall hδ hR.le] at h
  exact ⟨δ+R,by linarith,fun _ hs => h hs⟩

/-- A norm bound at a smaller radius, hence the required one-sided bound. -/
theorem bound_of_disk (hF : Differentiable ℂ F) (hex : Expansion F a q)
    (hR : 0 < R) (hr : R < R')
    (hn : ∀ s ∈ ball (a:ℂ) R', F s ≠ 0) :
    ∃ M : ℕ, ∀ n : ℕ, |q n| ≤ (M:ℝ) / R^(n+1) := by
  let H : ℂ → ℂ := fun z => -logDeriv F (a-z)
  have hd : DifferentiableOn ℂ H (ball 0 R') := by
    intro z hz
    have hs : (a:ℂ)-z ∈ ball (a:ℂ) R' := by
      simpa only [mem_ball,dist_eq_norm,sub_zero,show (a:ℂ)-z-a = -z by ring,norm_neg] using hz
    have hh : DifferentiableAt ℂ (logDeriv F) (a-z) :=
      (hF.deriv _).div (hF _) (hn _ hs)
    exact (hh.comp z ((hasDerivAt_id' z).const_sub (a:ℂ)).differentiableAt).neg.differentiableWithinAt
  have hcoeff : ∀ n, coeff H n = (q n:ℂ) := (from_series (L:=H) (c:=fun n => (q n:ℂ)) hex).2
  have hz : (R:ℂ) ∈ ball (0:ℂ) R' := by rwa [mem_ball,dist_zero_right,Complex.norm_of_nonneg hR.le]
  have hs : Summable (fun n : ℕ => |q n| * R^n) := by
    simpa only [hcoeff,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hR] using
      (sum_on_ball hd hz).summable.norm
  obtain ⟨M,hM⟩ := exists_nat_gt ((∑' n : ℕ, |q n| * R^n) * R)
  refine ⟨M,fun n => ?_⟩
  rw [le_div_iff₀ (by positivity : 0 < R^(n+1)),pow_succ,← mul_assoc]
  exact (mul_le_mul_of_nonneg_right (hs.le_tsum n (fun i _ => by positivity)) hR.le).trans hM.le

theorem lower_of_closed (hF : Differentiable ℂ F) (hex : Expansion F a q) (hR : 0 < R)
    (hn : ∀ s ∈ closedBall (a:ℂ) R, F s ≠ 0) : Lower q R := by
  obtain ⟨T,hT,h⟩ := expand_closed hF.continuous hR hn
  obtain ⟨M,hM⟩ := bound_of_disk hF hex hR hT h
  exact ⟨M,fun n => by linarith only [(abs_le.mp (hM n)).1]⟩

theorem fixed_radius (hF : Differentiable ℂ F) (hex : Expansion F a q) (ha : 1 < a)
    (hn : ∀ s : ℂ, 1 ≤ s.re → F s ≠ 0) :
    ∃ R : ℝ, a-1 < R ∧ R < a-1/2 ∧ Lower q R := by
  have h0 : 0 < a-1 := by linarith
  have hc : ∀ s ∈ closedBall (a:ℂ) (a-1), F s ≠ 0 := by
    intro s hs
    apply hn
    rw [mem_closedBall,dist_comm,dist_eq_norm] at hs
    have h := (Complex.re_le_norm ((a:ℂ)-s)).trans hs
    rw [sub_re,ofReal_re] at h
    linarith
  obtain ⟨T,hT,h⟩ := expand_closed hF.continuous h0 hc
  obtain ⟨r,h₁,h₂⟩ := exists_between (show a-1 < min T (a-1/2) from lt_min hT (by linarith))
  obtain ⟨M,hM⟩ := bound_of_disk hF hex (h0.trans h₁) (lt_min_iff.mp h₂).1 h
  exact ⟨r,h₁,(lt_min_iff.mp h₂).2,M,fun n => by linarith only [(abs_le.mp (hM n)).1]⟩

/-- A radius for each real centre is available unconditionally from the
closed right edge. Reaching every point asks for a specific dependence. -/
def center (k : ℕ) : ℝ := k + 2
def edge (k : ℕ) : ℝ := 1/2 + 1/((k:ℝ)+3)
def radius (k : ℕ) : ℝ := center k - edge k

theorem geometry (k : ℕ) :
    1 < center k ∧ 0 < radius k ∧ center k - 1 < radius k ∧ radius k < center k - 1/2 := by
  have he : 0 < 1/((k:ℝ)+3) := by positivity
  have hu : 1/((k:ℝ)+3) < 1/2 := one_div_lt_one_div_of_lt (by norm_num) (by linarith)
  unfold radius center edge
  exact ⟨by linarith,by linarith,by linarith,by linarith⟩

theorem covers {s : ℂ} (hs : 1/2 < s.re) :
    ∀ᶠ k : ℕ in atTop, dist s (center k : ℂ) < radius k := by
  let ε := (s.re-1/2)/2
  have hp : 0 < ε := by unfold ε; linarith
  obtain ⟨N,hN⟩ := exists_nat_gt (max (1/ε) (s.re+1+s.im^2/ε))
  filter_upwards [eventually_ge_atTop N] with k hk
  have h := hN.trans_le (show (N:ℝ) ≤ k by exact_mod_cast hk)
  have hh := (max_lt_iff.mp h).2
  have ha : 1/((k:ℝ)+3) < ε := by
    rw [div_lt_iff₀ (by positivity : 0 < (k:ℝ)+3),mul_comm,← div_lt_iff₀ hp]
    linarith [(max_lt_iff.mp h).1]
  have hu : ε < s.re - edge k := by unfold edge ε at *; linarith
  have hv : s.im^2 / ε < 2*center k - s.re - edge k := by
    unfold center edge
    linarith only [hh,show 0 ≤ (k:ℝ) by positivity,
      show 1/((k:ℝ)+3) < 1/2 from one_div_lt_one_div_of_lt (by norm_num) (by linarith)]
  have hw := (div_lt_iff₀ hp).mp hv
  have hi : 0 < 2*center k - s.re - edge k := lt_of_le_of_lt (by positivity) hv
  rw [dist_eq_norm, ← sq_lt_sq₀ (norm_nonneg _) (geometry k).2.1.le,Complex.sq_norm,
    Complex.normSq_apply,sub_re,sub_im,ofReal_re,ofReal_im,sub_zero,radius]
  nlinarith only [hw,mul_lt_mul_of_pos_right hu hi]

theorem inside (k : ℕ) {s : ℂ} (h : s ∈ closedBall (center k:ℂ) (radius k)) :
    1/2 < s.re := by
  rw [mem_closedBall,dist_comm,dist_eq_norm] at h
  have e := (Complex.re_le_norm _).trans h
  rw [sub_re,ofReal_re] at e
  linarith only [e,(geometry k).2.2.2]

end FieldTarget.Newton
end
#print axioms FieldTarget.Newton.fixed_radius
#print axioms FieldTarget.Newton.covers
