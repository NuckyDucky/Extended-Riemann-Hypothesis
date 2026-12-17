import SquareLogTail

/-! The Taylor coefficients are recovered by enlarging finite sets of roots.
An arbitrary finite starting set is allowed. The first coefficient will
give absolute convergence once we know the sector containing the nodes. -/
noncomputable section
namespace FieldTarget.NewtonReview.SquareTest
open Filter Topology Metric Finset
variable {F : ℂ → ℂ} {a : ℝ} {b : ℕ → ℂ}

theorem enlarged_sum (hF : Differentiable ℂ F) (h0 : F a ≠ 0) (hs : SmallDisks F)
    (hc : LocalSeries F a (fun k => -b k)) (S : Finset ℂ) {ε : ℝ} (hε : 0 < ε) :
    ∃ T : Finset ℂ, S ⊆ T ∧ ∀ k : ℕ, ‖(∑ x ∈ T, atom F a k x) - b k‖ ≤ ((k:ℝ)+1)*ε := by
  classical
  let δ := ε/16
  have hd : 0 < δ := by unfold δ; positivity
  have hg := hs.const_mul (F a)⁻¹
  have hS : ∀ᶠ n : ℕ in atTop, ∀ x ∈ S, 4*‖(a:ℂ)-x‖ < (n:ℝ)^2 :=
    (eventually_all_finset S).mpr fun x _ => square_top.eventually_gt_atTop _
  obtain ⟨n,hb,hA,hR,ht⟩ := ((hg (δ/4) (by positivity)).and
    ((square_top.eventually_gt_atTop (2*‖(a:ℂ)‖)).and
    ((square_top.eventually_gt_atTop 16).and hS))).exists
  let R := (n:ℝ)^2/4
  have hr : 4 ≤ R := by unfold R; linarith
  obtain ⟨U,w,hu,_,_⟩ := finite_part hF h0 (d:=R) (by linarith) hc
  have he (x : ℂ) : x ∈ U ↔ ‖(a:ℂ)-x‖ ≤ R ∧ F x = 0 := by
    rw [hu,mem_closedBall,dist_comm,dist_eq_norm]
  obtain ⟨G,hG,ha,hne,hm,hg'⟩ := peel_disk U hF h0 he hc
  have bound (z : ℂ) (hz : ‖z‖ = 2*R) : ‖G (a-z)/G a‖ ≤ Real.exp (δ*R) := by
    apply (hm z hz).trans
    have ha' : ‖(a:ℂ)-z‖ ≤ (n:ℝ)^2 := by
      apply (norm_sub_le _ _).trans
      unfold R at hz
      linarith
    rw [div_eq_inv_mul,show δ*R = δ/4*(n:ℝ)^2 by unfold R; ring]
    exact (hb _ ha').le
  refine ⟨S ∪ U,subset_union_left,fun k => ?_⟩
  have same : ∑ x ∈ U, atom F a k x = ∑ x ∈ S ∪ U, atom F a k x := by
    apply sum_subset subset_union_right
    intro x hx hnot
    have hle := ht x ((mem_union.mp hx).resolve_right hnot)
    exact atom_zero hF (fun e => hnot ((he x).mpr ⟨by unfold R; linarith,e⟩)) a k
  rw [← same,sub_eq_neg_add]
  simpa only [show 16*δ = ε by unfold δ; ring] using
    residual_estimate hr hd hG ha hne bound hg' k

/-- Absolute convergence upgrades the cofinal finite approximations to an
unordered sum with the prescribed value. -/
theorem trace_of_summable (hF : Differentiable ℂ F) (h0 : F a ≠ 0) (hs : SmallDisks F)
    (hc : LocalSeries F a (fun k => -b k)) (k : ℕ)
    (sm : Summable (atom F a k)) : HasSum (atom F a k) (b k) := by
  suffices h : ∑' x, atom F a k x = b k by rw [← h]; exact sm.hasSum
  by_contra hn
  let r := dist (∑' x, atom F a k x) (b k)
  have hr : 0 < r := dist_pos.mpr hn
  have ht : Tendsto (fun U : Finset ℂ => ∑ x ∈ U, atom F a k x)
      atTop (𝓝 (∑' x, atom F a k x)) := sm.hasSum
  obtain ⟨S,hS⟩ := eventually_atTop.mp (ht.eventually (ball_mem_nhds _ (half_pos hr)))
  obtain ⟨T,hT,hb⟩ := enlarged_sum hF h0 hs hc S (ε:=r/2/(k+1)) (by positivity)
  have h1 := hb k
  rw [mul_div_cancel₀ _ (by positivity : (k:ℝ)+1 ≠ 0),← dist_eq_norm] at h1
  have h2 := hS T hT
  have h3 : r ≤ _ := dist_triangle (∑' x, atom F a k x) (∑ x ∈ T, atom F a k x) (b k)
  rw [dist_comm] at h2
  linarith only [h1,h2,h3]

end FieldTarget.NewtonReview.SquareTest
end
#print axioms FieldTarget.NewtonReview.SquareTest.enlarged_sum
#print axioms FieldTarget.NewtonReview.SquareTest.trace_of_summable
