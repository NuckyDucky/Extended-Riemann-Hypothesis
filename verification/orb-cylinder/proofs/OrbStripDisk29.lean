import OrbStripOrbit29
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Positivity

/-! A scalar parameter version of the Schwarz lemma gives exponential
diameter decay under strict disk inclusion. This needs only the complete
Euclidean plane and gives the same limit for both marked seeds. -/

noncomputable section
namespace OrbStrip
open Filter Topology Metric Set

variable {c : ℂ} {R A : ℝ} {f : ℂ → ℂ}

theorem room (hR : 0 < R) (hf : Continuous f)
    (hm : MapsTo f (closedBall c R) (ball c R)) :
    ∃ A : ℝ, 1 < A ∧ ∀ z ∈ closedBall c R, A * dist (f z) c ≤ R := by
  have hn : (closedBall c R).Nonempty := ⟨c, mem_closedBall_self hR.le⟩
  obtain ⟨x,hx,hmax⟩ := (isCompact_closedBall c R).exists_isMaxOn hn
    (show Continuous (fun z => dist (f z) c) from hf.dist continuous_const).continuousOn
  let m := dist (f x) c
  have h0 : 0 ≤ m := dist_nonneg
  have h1 : m < R := mem_ball.mp (hm hx)
  have hd : 0 < m + 1 := by linarith
  have ha : 1 < (R+1)/(m+1) := by rw [lt_div_iff₀ hd]; linarith
  refine ⟨(R+1)/(m+1),ha,?_⟩
  intro z hz
  have hz' : dist (f z) c ≤ m := hmax hz
  refine (mul_le_mul_of_nonneg_left hz' (by linarith : 0 ≤ (R+1)/(m+1))).trans ?_
  rw [div_mul_eq_mul_div, div_le_iff₀ hd]
  nlinarith

theorem diameter_bound (hf : Differentiable ℂ f)
    (ha : 1 < A) (hb : ∀ z ∈ closedBall c R, A * dist (f z) c ≤ R)
    (n : ℕ) (x y : ℂ) (hx : x ∈ closedBall c R) (hy : y ∈ closedBall c R) :
    dist (f^[n] x) (f^[n] y) ≤ 2 * R * (1/A)^n := by
  induction n generalizing x y with
  | zero =>
    simp only [Function.iterate_zero_apply, pow_zero, mul_one]
    have h1 := mem_closedBall.mp hx
    have h2 := mem_closedBall.mp hy
    have h3 := dist_triangle x c y
    rw [dist_comm c y] at h3
    linarith
  | succ n ih =>
    let g (t z : ℂ) := c + t * (f z - c)
    have gm (t : ℂ) (ht : t ∈ ball (0:ℂ) A) (z : ℂ) (hz : z ∈ closedBall c R) :
        g t z ∈ closedBall c R := by
      have ht' : ‖t‖ ≤ A := (by simpa [mem_ball] using ht : ‖t‖ < A).le
      rw [mem_closedBall, dist_eq_norm_sub]
      dsimp only [g]
      rw [add_sub_cancel_left, norm_mul, ← dist_eq_norm_sub]
      exact (mul_le_mul_of_nonneg_right ht' dist_nonneg).trans (hb z hz)
    let F (t : ℂ) := f^[n] (g t x) - f^[n] (g t y)
    have dh : Differentiable ℂ F := by
      have dx : Differentiable ℂ (fun t => g t x) := by unfold g; fun_prop
      have dy : Differentiable ℂ (fun t => g t y) := by unfold g; fun_prop
      exact ((hf.iterate n).comp dx).sub ((hf.iterate n).comp dy)
    have h0 : F 0 = 0 := by simp [F,g]
    have hm : MapsTo F (ball 0 A) (closedBall (F 0) (2 * R * (1/A)^n)) := by
      intro t ht
      rw [mem_closedBall, h0, dist_zero_right]
      simpa only [F, dist_eq_norm_sub] using ih _ _ (gm t ht x hx) (gm t ht y hy)
    have h1 : (1 : ℂ) ∈ ball (0 : ℂ) A := by simpa [mem_ball] using ha
    have h := Complex.dist_le_div_mul_dist_of_mapsTo_ball dh.differentiableOn hm h1
    have hg (z : ℂ) : g 1 z = f z := by simp [g]
    rw [h0, dist_zero_right, dist_zero_right, norm_one, mul_one] at h
    change ‖f^[n] (g 1 x) - f^[n] (g 1 y)‖ ≤ _ at h
    rw [hg, hg, ← dist_eq_norm_sub] at h
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, pow_succ]
    exact h.trans_eq (by ring)

theorem strict_disk_limit (hR : 0 < R) (hf : Differentiable ℂ f)
    (hm : MapsTo f (closedBall c R) (ball c R)) :
    ∃ z ∈ ball c R, f z = z ∧ ∃ q : ℝ, 0 < q ∧ q < 1 ∧
      ∀ x ∈ closedBall c R,
        (∀ n : ℕ, dist (f^[n] x) z ≤ 2*R*q^n) ∧
          Tendsto (fun n => f^[n] x) atTop (𝓝 z) := by
  obtain ⟨A,ha,hb⟩ := room hR hf.continuous hm
  have ha0 : 0 < A := by linarith
  have hq0 : 0 < 1 / A := one_div_pos.mpr ha0
  have hq1 : 1 / A < 1 := by rw [div_lt_iff₀ ha0]; linarith
  have ht : Tendsto (fun n : ℕ => 2*R*(1/A)^n) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one hq0.le hq1).const_mul (2*R)
  have hm' : MapsTo f (closedBall c R) (closedBall c R) :=
    fun _ h => ball_subset_closedBall (hm h)
  have hc : c ∈ closedBall c R := mem_closedBall_self hR.le
  have hs : CauchySeq (fun n => f^[n] c) := by
    refine cauchySeq_of_le_tendsto_0' _ ?_ ht
    intro n m hnm
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hnm
    rw [Function.iterate_add_apply]
    exact diameter_bound hf ha hb n _ _ hc (hm'.iterate k hc)
  obtain ⟨z,hz⟩ := cauchySeq_tendsto_of_complete hs
  have hzD : z ∈ closedBall c R :=
    isClosed_closedBall.mem_of_tendsto hz (Eventually.of_forall fun n => hm'.iterate n hc)
  have hfix : f z = z := by
    have hz' : Tendsto (fun n : ℕ => f^[n+1] c) atTop (𝓝 z) :=
      (tendsto_add_atTop_iff_nat 1).mpr hz
    apply tendsto_nhds_unique _ hz'
    simpa only [Function.comp_def, Function.iterate_succ_apply'] using
      (hf.continuous.tendsto z).comp hz
  have hiter (n : ℕ) : f^[n] z = z := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', ih, hfix]
  refine ⟨z, by simpa only [hfix] using hm hzD, hfix, 1/A, hq0, hq1, ?_⟩
  intro x hx
  have h (n : ℕ) : dist (f^[n] x) z ≤ 2*R*(1/A)^n := by
    simpa only [hiter] using diameter_bound hf ha hb n x z hx hzD
  refine ⟨h,Metric.tendsto_nhds.mpr ?_⟩
  intro ε hε
  exact (ht.eventually (gt_mem_nhds hε)).mono fun n hn => (h n).trans_lt hn

theorem capture_by_disk {L : ℂ} (hR : 0 < R)
    (hm : MapsTo (ret L) (closedBall c R) (ball c R))
    (h0 : (0:ℂ) ∈ closedBall c R)
    (h1 : L ∈ closedBall c R ∨ ret L L ∈ closedBall c R) :
    captured L := by
  have hf : Differentiable ℂ (ret L) :=
    fun z => (ret_derivative L z).differentiableAt
  obtain ⟨z,_,_,_,_,_,hh⟩ := strict_disk_limit hR hf hm
  apply captured_of_limit (p := pairAt L z)
  apply cap_of_seed_limits (hh 0 h0).2
  rcases h1 with h | h
  · exact (hh L h).2
  · apply (tendsto_add_atTop_iff_nat 1).mp
    simpa only [Function.iterate_succ_apply] using (hh _ h).2

end OrbStrip

#print axioms OrbStrip.diameter_bound
#print axioms OrbStrip.strict_disk_limit
#print axioms OrbStrip.capture_by_disk
