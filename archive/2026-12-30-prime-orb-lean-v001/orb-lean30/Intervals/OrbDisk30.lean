import GaussianLogDerivativeDisk
import Mathlib.Analysis.Complex.CanonicalDecomposition
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Tactic

/-!
A disk estimate used to treat cancellation before applying the
logarithmic derivative bound. Common zeros are allowed. We use
Mathlib's finite canonical decomposition (S. Kebekus).
-/
noncomputable section
namespace PrimeOrb.Continuous.Disk
open Complex Function MeromorphicOn Metric Set Filter
open scoped Topology ComplexConjugate Classical
set_option maxHeartbeats 1300000
variable {f g : ℂ → ℂ} {R : ℝ}

theorem reciprocal_analytic {w : ℂ} (hw : w ∈ ball (0:ℂ) R) :
    AnalyticOnNhd ℂ (canonicalFactor R w)⁻¹ (closedBall (0:ℂ) R) := by
  intro z hz
  rw [mem_ball_zero_iff] at hw
  rw [mem_closedBall_zero_iff] at hz
  have hr := lt_of_le_of_lt (norm_nonneg _) hw
  have ne : (R:ℂ)^2 - conj w * z ≠ 0 := by
    apply sub_ne_zero.mpr
    apply ne_of_apply_ne norm
    rw [norm_mul,norm_conj,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr,sq]
    exact ne_of_gt ((mul_le_mul_of_nonneg_left hz (norm_nonneg _)).trans_lt
      (mul_lt_mul_of_pos_right hw hr))
  have e : (canonicalFactor R w)⁻¹ =
      (fun z : ℂ => (R:ℂ)*(z-w)/((R:ℂ)^2-conj w*z)) := by
    ext u
    simp only [Pi.inv_apply,canonicalFactor_apply,inv_div]
  rw [e]
  exact (analyticAt_const.mul (analyticAt_id.sub analyticAt_const)).div
    (analyticAt_const.sub (analyticAt_const.mul analyticAt_id)) ne

def correction (f : ℂ → ℂ) (R : ℝ) : ℂ → ℂ :=
  ∏ᶠ u, (canonicalFactor R u) ^ (-divisor f (ball (0:ℂ) R) u)

theorem correction_analytic (hf : AnalyticOnNhd ℂ f (closedBall 0 R)) :
    AnalyticOnNhd ℂ (correction f R) (closedBall 0 R) := by
  intro z hz
  refine finprod_induction (fun h : ℂ → ℂ => AnalyticAt ℂ h z)
    analyticAt_const (fun _ _ ha hb => ha.mul hb) fun u => ?_
  by_cases hu : u ∈ ball (0:ℂ) R
  · have h : 0 ≤ divisor f (ball 0 R) u := (hf.mono ball_subset_closedBall).divisor_nonneg u
    obtain ⟨n,hn⟩ := Int.eq_ofNat_of_zero_le h
    rw [hn,zpow_neg,zpow_natCast,← inv_pow]
    exact (reciprocal_analytic hu z hz).pow n
  · simp only [(divisor f (ball 0 R)).apply_eq_zero_of_notMem hu,neg_zero,zpow_zero]
    exact analyticAt_const

theorem correction_norm {z : ℂ} (hz : z ∈ sphere (0:ℂ) R) :
    ‖correction f R z‖ = 1 := by
  apply norm_finprod_canonicalFactor_zpow_eq_one _ hz
  intro u hu
  by_contra h
  exact hu (by simp [(divisor f (ball 0 R)).apply_eq_zero_of_notMem h])

theorem bound {B : ℝ} (hr : 0 < R)
    (hf : AnalyticOnNhd ℂ f (closedBall 0 R)) (hB : ∀ z ∈ sphere (0:ℂ) R, ‖f z‖ ≤ B) :
    ∀ z ∈ closedBall (0:ℂ) R, ‖f z‖ ≤ B := by
  have h : DiffContOnCl ℂ f (ball (0:ℂ) R) := by
    refine ⟨(hf.mono ball_subset_closedBall).differentiableOn,?_⟩
    rw [closure_ball 0 hr.ne']
    exact hf.continuousOn
  rw [← frontier_ball (0:ℂ) hr.ne'] at hB
  rw [← closure_ball (0:ℂ) hr.ne']
  exact fun _ hx => Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball h hB hx

theorem deflate (hr : 0 < R) (hf : AnalyticOnNhd ℂ f (closedBall 0 R)) (h0 : f 0 ≠ 0) :
    ∃ g : ℂ → ℂ, AnalyticOnNhd ℂ g (closedBall 0 R) ∧
      (∀ u ∈ ball (0:ℂ) R, g u ≠ 0) ∧ ‖f 0‖ ≤ ‖g 0‖ ∧
      ∀ z ∈ sphere (0:ℂ) R, ‖g z‖ = ‖f z‖ := by
  have h0r := mem_closedBall_self (x := (0:ℂ)) hr.le
  have hn : meromorphicOrderAt f 0 ≠ ⊤ := by
    rw [((hf 0 h0r).meromorphicNFAt.meromorphicOrderAt_eq_zero_iff).mpr h0]
    simp
  obtain ⟨g,D⟩ := hf.meromorphicOn.exists_canonicalDecomp fun z =>
    hf.meromorphicOn.meromorphicOrderAt_ne_top_of_isPreconnected
      (convex_closedBall (0:ℂ) R).isPreconnected h0r z.2 hn
  have hg : AnalyticOnNhd ℂ g (closedBall 0 R) := by
    apply D.meromorphicNFOn.divisor_nonneg_iff_analyticOnNhd.mp
    intro z
    rw [D.divisor_eq_divisor hr]
    exact (hf.mono sphere_subset_closedBall).divisor_nonneg z
  have hc := correction_analytic hf
  have hfg (z : ℂ) (hz : z ∈ closedBall (0:ℂ) R) : f z = correction f R z * g z := by
    have hU : Preperfect (closedBall (0:ℂ) R) := by
      rw [← closure_ball 0 hr.ne']
      exact isOpen_ball.perfect_closure.preperfect
    have ha := (hc z hz).mul (hg z hz)
    have he : f =ᶠ[𝓝[≠] z] (correction f R * g) :=
      (hf z hz).meromorphicAt.eventuallyEq_nhdsNE_of_eventuallyEq_codiscreteWithin_preperfect
        ha.meromorphicAt hz hU D.eventuallyEq
    exact ((hf z hz).meromorphicNFAt.eventuallyEq_nhdsNE_iff_eventuallyEq_nhds
      ha.meromorphicNFAt |>.mp he).eq_of_nhds
  refine ⟨g,hg,D.ne_zero,?_,?_⟩
  · have hc0 : ‖correction f R 0‖ ≤ 1 :=
      bound hr hc (fun _ h => (correction_norm h).le) _ h0r
    rw [hfg 0 h0r,norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) hc0
  · intro z hz
    rw [hfg z (sphere_subset_closedBall hz),norm_mul,correction_norm hz,one_mul]


/-- Assume that f = qg, with q analytic and zero-free. Both f and g
may vanish. Only g is deflated. On the boundary the new functions
have exactly the old moduli, while neither value at the center shrinks. -/
theorem quotient_disk {q : ℂ → ℂ} {r d b B b' B' : ℝ}
    (hd : 0 < d) (hr : 0 ≤ r) (hrd : r+d < R)
    (hg : AnalyticOnNhd ℂ g (closedBall 0 R))
    (hq : AnalyticOnNhd ℂ q (closedBall 0 R))
    (qn : ∀ z ∈ ball (0:ℂ) R, q z ≠ 0)
    (eq : ∀ z ∈ closedBall (0:ℂ) R, q z * g z = f z)
    (hb : 0 < b) (h0 : b ≤ ‖g 0‖) (hb' : 0 < b') (h0' : b' ≤ ‖f 0‖)
    (hB : ∀ z ∈ sphere (0:ℂ) R, ‖g z‖ ≤ B)
    (hB' : ∀ z ∈ sphere (0:ℂ) R, ‖f z‖ ≤ B')
    {u : ℂ} (hu : ‖u‖ ≤ r) :
    ‖logDeriv q u‖ ≤ (2*(r+d)/(R-(r+d))/d) *
      ((Real.log B'-Real.log b'+1)+(Real.log B-Real.log b+1)) := by
  have hR : 0 < R := by linarith
  have zero : (0:ℂ) ∈ closedBall 0 R := mem_closedBall_self hR.le
  obtain ⟨G,hG,hn,hc,hs⟩ := deflate hR hg (norm_pos_iff.mp (hb.trans_le h0))
  let H := q * G
  have hH : AnalyticOnNhd ℂ H (closedBall 0 R) := fun z hz => (hq z hz).mul (hG z hz)
  have hH0 : b' ≤ ‖H 0‖ := by
    rw [← eq 0 zero,norm_mul] at h0'
    rw [show H 0 = q 0 * G 0 from rfl, norm_mul]
    exact h0'.trans (mul_le_mul_of_nonneg_left hc (norm_nonneg _))
  have hHn : ∀ z ∈ ball (0:ℂ) R, H z ≠ 0 := fun z hz => mul_ne_zero (qn z hz) (hn z hz)
  have hhB := bound hR hH (B := B') (by
    intro z hz
    change ‖q z * G z‖ ≤ _
    rw [norm_mul,hs z hz,← norm_mul,eq _ (sphere_subset_closedBall hz)]
    exact hB' _ hz)
  have hgB := bound hR hG (B := B) (fun z hz => (hs z hz).le.trans (hB z hz))
  have gh := AlpogeSuperZeta.logDeriv_le_disk_buffer hd hr hrd hb (h0.trans hc)
    (hG.mono ball_subset_closedBall).differentiableOn hn
    (fun z hz => hgB z (ball_subset_closedBall hz)) hu
  have fh := AlpogeSuperZeta.logDeriv_le_disk_buffer hd hr hrd hb' hH0
    (hH.mono ball_subset_closedBall).differentiableOn hHn
    (fun z hz => hhB z (ball_subset_closedBall hz)) hu
  have hu' := mem_ball_zero_iff.mpr (show ‖u‖ < R by linarith)
  have hu'' := ball_subset_closedBall hu'
  have id : logDeriv q u = logDeriv H u - logDeriv G u := by
    rw [show H = q * G from rfl,logDeriv_mul u (qn u hu') (hn u hu')
      (hq u hu'').differentiableAt (hG u hu'').differentiableAt,add_sub_cancel_right]
  rw [id, mul_add]
  exact (norm_sub_le _ _).trans (add_le_add fh gh)

end PrimeOrb.Continuous.Disk
#print axioms PrimeOrb.Continuous.Disk.reciprocal_analytic
#print axioms PrimeOrb.Continuous.Disk.correction_analytic
#print axioms PrimeOrb.Continuous.Disk.correction_norm
#print axioms PrimeOrb.Continuous.Disk.bound
#print axioms PrimeOrb.Continuous.Disk.deflate
#print axioms PrimeOrb.Continuous.Disk.quotient_disk
