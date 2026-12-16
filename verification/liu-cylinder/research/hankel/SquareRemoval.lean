import SquareFinite
import SquareRigidity

/-! Remove only the zeros in the inner disk, with their analytic orders.
On the doubled circle every removed linear factor, normalized at the
center, has absolute value at least one. -/
noncomputable section
namespace FieldTarget.NewtonReview.SquareTest
open Filter Metric Topology Finset Complex

def atom (F : ℂ → ℂ) (a : ℝ) (k : ℕ) (x : ℂ) : ℂ :=
  (analyticOrderNatAt F x : ℂ) * node a x ^ (k+1)

theorem atom_zero {F : ℂ → ℂ} (hF : Differentiable ℂ F)
    {x : ℂ} (hx : F x ≠ 0) (a : ℝ) (k : ℕ) : atom F a k x = 0 := by
  simp [atom,analyticOrderNatAt,(hF.analyticAt x).analyticOrderAt_eq_zero.mpr hx]

variable {F G : ℂ → ℂ} {a R : ℝ} {c : ℕ → ℂ}

private theorem order_peel {x z : ℂ} {k : ℕ}
    (he : F = fun w => (w-x)^k * G w) (hg : Differentiable ℂ G)
    (hn : G x ≠ 0) : analyticOrderNatAt F z =
      if z = x then k else analyticOrderNatAt G z := by
  classical
  have ht : AnalyticAt ℂ (fun w : ℂ => w-x) z := analyticAt_id.sub analyticAt_const
  change F = ((· - x) ^ k) * G at he
  rw [he,analyticOrderNatAt,analyticOrderAt_mul (ht.pow _) (hg.analyticAt z)]
  by_cases hz : z = x
  · subst z
    simp [(hg.analyticAt x).analyticOrderAt_eq_zero.mpr hn]
  · rw [analyticOrderAt_pow ht,analyticOrderAt_id_sub_const_of_ne hz]
    simp [hz,analyticOrderNatAt]

private theorem boundary_peel {x : ℂ} {k : ℕ} (hx : ‖(a:ℂ)-x‖ ≤ R)
    (hax : (a:ℂ)-x ≠ 0) (he : F = fun z => (z-x)^k * G z)
    (z : ℂ) (hz : ‖z‖ = 2*R) :
    ‖G (a-z) / G a‖ ≤ ‖F (a-z) / F a‖ := by
  have hl : ‖(a:ℂ)-x‖ ≤ ‖(a:ℂ)-z-x‖ := by
    have h := norm_sub_norm_le z ((a:ℂ)-x)
    rw [norm_sub_rev z, show (a:ℂ)-x-z=a-z-x by ring] at h
    linarith
  rw [he,show (a-z-x)^k * G (a-z) / (((a:ℂ)-x)^k * G a) =
    (((a:ℂ)-z-x)/((a:ℂ)-x))^k * (G (a-z)/G a) by rw [div_pow,div_mul_div_comm],
    norm_mul,norm_pow,norm_div ((a:ℂ)-z-x) ((a:ℂ)-x)]
  exact le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ ((one_le_div (norm_pos_iff.mpr hax)).mpr hl))

theorem peel_disk (S : Finset ℂ) (hF : Differentiable ℂ F) (h0 : F a ≠ 0)
    (hz : ∀ x, x ∈ S ↔ ‖(a:ℂ)-x‖ ≤ R ∧ F x = 0)
    (hc : LocalSeries F a c) :
    ∃ G : ℂ → ℂ, Differentiable ℂ G ∧ G a ≠ 0 ∧
      (∀ z : ℂ, ‖z‖ ≤ R → G (a-z) ≠ 0) ∧
      (∀ z : ℂ, ‖z‖ = 2*R → ‖G (a-z)/G a‖ ≤ ‖F (a-z)/F a‖) ∧
      LocalSeries G a (fun n => c n + ∑ x ∈ S, atom F a n x) := by
  classical
  induction S using Finset.induction_on generalizing F c with
  | empty =>
    refine ⟨F,hF,h0,?_,fun _ _ => le_rfl,by simpa using hc⟩
    intro z h hzero
    exact notMem_empty ((a:ℂ)-z) ((hz _).mpr ⟨by simpa using h,hzero⟩)
  | @insert x S hx ih =>
    obtain ⟨hxR,hx0⟩ := (hz x).mp (mem_insert_self _ _)
    obtain ⟨k,G,_,hg,hgx,he⟩ := remove_zero hF h0 hx0
    have hax : (a:ℂ)-x ≠ 0 := sub_ne_zero.mpr (fun e => h0 (e ▸ hx0))
    have hg0 : G a ≠ 0 := by intro h; apply h0; simp [he,h]
    have hgzero (z : ℂ) : z ∈ S ↔ ‖(a:ℂ)-z‖ ≤ R ∧ G z = 0 := by
      by_cases h : z = x
      · simp [h,hx,hgx]
      have hh := hz z
      rw [mem_insert,or_iff_right h,he,mul_eq_zero,
        or_iff_right (pow_ne_zero _ (sub_ne_zero.mpr h))] at hh
      exact hh
    obtain ⟨U,hu,hu0,hne,hb,hc'⟩ := ih hg hg0 hgzero (remove_series he hg hax hg0 hc)
    refine ⟨U,hu,hu0,hne,fun z h => (hb z h).trans (boundary_peel hxR hax he z h),?_⟩
    have same (n : ℕ) : ∑ z ∈ S, atom F a n z = ∑ z ∈ S, atom G a n z := by
      refine sum_congr rfl fun z hz' => ?_
      have h : z ≠ x := fun e => hx (e ▸ hz')
      rw [atom,order_peel he hg hgx,ite_eq_right h,atom]
    have here (n : ℕ) : atom F a n x = (k:ℂ) / ((a:ℂ)-x)^(n+1) := by
      rw [atom,order_peel he hg hgx,ite_eq_left rfl,node,inv_pow,div_eq_mul_inv]
    simp only [Finset.sum_insert hx,same,here,← add_assoc]
    exact hc'

end FieldTarget.NewtonReview.SquareTest
end
#print axioms FieldTarget.NewtonReview.SquareTest.peel_disk
