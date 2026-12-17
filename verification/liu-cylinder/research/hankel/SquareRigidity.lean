import LiuNewtonShell
import SuperZeta.DiskRigidity

/-! The old Super Zeta disk argument with arbitrary finite multiplicities.
A finite zero set and sublinear logarithmic growth force bounded ratios
along any path escaping to infinity with bounded ratios of radii. -/

noncomputable section
namespace FieldTarget.NewtonReview.SquareTest
open Filter Metric Topology

/-- At radii n² the logarithm of the maximum modulus is o(n²) from above. -/
def SmallDisks (F : ℂ → ℂ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
    ∀ z : ℂ, ‖z‖ ≤ (n:ℝ)^2 → ‖F z‖ < Real.exp (ε * (n:ℝ)^2)

theorem square_top : Tendsto (fun n : ℕ => (n:ℝ)^2) atTop atTop :=
  (tendsto_pow_atTop (by decide : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop

theorem small_exp_top {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ => Real.exp (ε * (n:ℝ)^2)) atTop atTop :=
  Real.tendsto_exp_atTop.comp (square_top.const_mul_atTop hε)

variable {F G : ℂ → ℂ}

theorem SmallDisks.const_mul (h : SmallDisks F) (c : ℂ) :
    SmallDisks (fun z => c * F z) := by
  intro ε hε
  have hp := half_pos hε
  filter_upwards [h _ hp,(small_exp_top hp).eventually_gt_atTop ‖c‖] with n hn hc
  intro z hz
  rw [norm_mul,show ε * (n:ℝ)^2 = ε/2 * (n:ℝ)^2 + ε/2 * (n:ℝ)^2 by ring, Real.exp_add]
  exact (mul_le_mul_of_nonneg_right hc.le (norm_nonneg _)).trans_lt
    (mul_lt_mul_of_pos_left (hn z hz) (Real.exp_pos _))

theorem SmallDisks.remove (h : SmallDisks F) {x : ℂ} {k : ℕ}
    (hg : Differentiable ℂ G) (he : F = fun z => (z-x)^k * G z) : SmallDisks G := by
  obtain ⟨C,hC⟩ := (isCompact_closedBall x 1).exists_bound_of_continuousOn hg.continuous.continuousOn
  intro ε hε
  filter_upwards [h ε hε,(small_exp_top hε).eventually_gt_atTop C] with n hn hh
  intro z hz
  rcases le_total ‖z-x‖ 1 with hl | hr
  · exact (hC _ (by rwa [mem_closedBall,dist_eq_norm])).trans_lt hh
  have hu := hn z hz
  rw [he,norm_mul,norm_pow] at hu
  exact lt_of_le_of_lt (le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ hr)) hu

/-- Super Zeta's normalized disk logarithm works for every positive
exponential budget. No choice of a global logarithm is needed. -/
theorem SmallDisks.constant (h : SmallDisks F) (hf : Differentiable ℂ F)
    (hne : ∀ z, F z ≠ 0) (z : ℂ) : F z = F 0 := by
  let g (y : ℂ) := (F 0)⁻¹ * F y
  have hg : Differentiable ℂ g := (differentiable_const _).mul hf
  have hn (w : ℂ) : g w ≠ 0 := mul_ne_zero (inv_ne_zero (hne _)) (hne _)
  have h0 : g 0 = 1 := inv_mul_cancel₀ (hne _)
  have hs : SmallDisks g := h.const_mul _
  suffices g z = 1 from (inv_mul_eq_one₀ (hne 0)).mp this |>.symm
  by_contra hne'
  have he : 0 < dist (g z) 1 := dist_pos.mpr hne'
  obtain ⟨δ,hδ,hc⟩ := Metric.continuousAt_iff.mp (Complex.continuous_exp.continuousAt
    (x := 0)) _ he
  let ε := δ/(16*(‖z‖+1))
  have hε : 0 < ε := by unfold ε; positivity
  obtain ⟨n,hb,hr⟩ := ((hs ε hε).and (square_top.eventually_gt_atTop (4*‖z‖))).exists
  have hp : 0 < (n:ℝ)^2 := by linarith [norm_nonneg z]
  obtain ⟨v,hv,hu⟩ := SuperZeta.DiskRigidity.exists_log_bound (q := g)
    hp (mul_pos hε hp) hg.differentiableOn (fun w _ => hn w) h0
    (fun w hw => hb w (mem_ball_zero_iff.mp hw).le) (z:=z) (by linarith)
  have hl : 8*ε*‖z‖ < δ := by
    have heq : ε*(16*(‖z‖+1)) = δ := div_mul_cancel₀ _ (by positivity)
    nlinarith [mul_nonneg hε.le (norm_nonneg z)]
  have hv' : dist v 0 < δ := by
    rw [dist_zero_right]
    apply hu.trans_lt
    rw [div_lt_iff₀ (by linarith : 0 < (n:ℝ)^2/2-‖z‖)]
    nlinarith only [mul_lt_mul_of_pos_right hl hp,mul_lt_mul_of_pos_left hr hδ]
  have hclose := hc hv'
  rw [hv,Complex.exp_zero] at hclose
  exact lt_irrefl _ hclose

/-- Repeated use of LiuNewtonShell.remove_zero retains the multiplicity of
each distinct root.  Along a path of bounded step ratios each removed factor
contributes one fixed bound, regardless of how large the index becomes. -/
theorem finite_ratio {a : ℝ} (hf : Differentiable ℂ F) (h0 : F a ≠ 0)
    (hs : SmallDisks F) (finite : Set.Finite {z | F z = 0})
    (v : ℕ → ℂ) (hv : Tendsto (fun n => ‖v n‖) atTop atTop)
    (hr : ∀ᶠ n : ℕ in atTop, ‖v (n+1)‖ ≤ 9 * ‖v n‖) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ‖F (v (n+1))‖ ≤ C * ‖F (v n)‖ := by
  classical
  suffices ∀ S : Finset ℂ, (∀ z, z ∈ S ↔ F z = 0) →
      ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ‖F (v (n+1))‖ ≤ C * ‖F (v n)‖ by
    exact this finite.toFinset (by simp)
  clear finite
  intro S
  induction S using Finset.induction_on generalizing F with
  | empty =>
    intro hz
    have hne (z : ℂ) : F z ≠ 0 := fun h => Finset.notMem_empty z ((hz z).mpr h)
    exact ⟨1,one_pos,.of_forall fun n => by rw [hs.constant hf hne,hs.constant hf hne (v n),one_mul]⟩
  | @insert x S hx ih =>
    intro hz
    obtain ⟨k,G,_,hg,hgx,he⟩ := remove_zero hf h0 ((hz x).mp (Finset.mem_insert_self _ _))
    have hg0 : G a ≠ 0 := by intro h; apply h0; simp [he,h]
    have hgzero (z : ℂ) : z ∈ S ↔ G z = 0 := by
      by_cases h : z = x
      · simp [h,hx,hgx]
      have hh := hz z
      rw [Finset.mem_insert,or_iff_right h,he,mul_eq_zero,
        or_iff_right (pow_ne_zero _ (sub_ne_zero.mpr h))] at hh
      exact hh
    obtain ⟨C,hC,hb⟩ := ih hg hg0 (hs.remove hg he) hgzero
    refine ⟨20^k*C,by positivity,?_⟩
    filter_upwards [hr,hb,hv.eventually_gt_atTop (2*‖x‖)] with n hn hm ht
    have hx' : ‖v (n+1)-x‖ ≤ 20*‖v n-x‖ := by
      linarith [norm_sub_le (v (n+1)) x, norm_sub_norm_le (v n) x, norm_nonneg x]
    rw [he,norm_mul,norm_pow,norm_mul,norm_pow]
    calc
      _ ≤ (20*‖v n-x‖)^k * (C*‖G (v n)‖) :=
        mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hx' _) hm (norm_nonneg _) (by positivity)
      _ = _ := by rw [mul_pow]; ring

end FieldTarget.NewtonReview.SquareTest
end

#print axioms FieldTarget.NewtonReview.SquareTest.finite_ratio
