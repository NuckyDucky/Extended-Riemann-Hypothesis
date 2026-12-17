import SquareMinor
/-! Once all nodes are real, one unfiltered coefficient sequence detects
positive zeros. The finite part at the distance of the offending zero
has terms of just one sign. -/
noncomputable section
namespace FieldTarget.NewtonReview.SquareTest
open Finset Filter Topology
open scoped ComplexConjugate

open Metric NumberField ArtinPrimitiveRootsConjecture

def Unfiltered (a : ℝ) (b : ℕ → ℂ) : Prop :=
  ∀ M : ℕ, ∃ m ≥ M, 0 ≤ (b m).re - a*(b (m+1)).re

theorem unfiltered_of_signs {a : ℝ} {b : ℕ → ℂ} (h : Signs a b) : Unfiltered a b := by
  intro M
  obtain ⟨m,hm,h0⟩ := signs_late h 1 (fun _ => 1) M
  exact ⟨m,hm,by simpa [Q_real] using h0⟩

theorem all_real_of_covers {D : ℂ → ℂ} {b : ℕ → ℂ} {a : ℝ}
    (hD : Differentiable ℂ D) (ha : D a ≠ 0) (hs : Germ D a b)
    (h : CoversZeros D a b) (x : ℂ) (hx : D x = 0) : x.im = 0 := by
  have hne : (a:ℂ) - x ≠ 0 := sub_ne_zero.mpr (fun he => ha (he.symm ▸ hx))
  let d := ‖(a:ℂ) - x‖
  have hd : 0 < d := norm_pos_iff.mpr hne
  have ht : LocalSeries D a (fun n => -b n) := by
    filter_upwards [hs] with z hz
    simpa only [neg_mul] using hz.neg
  obtain ⟨s,w,hx',hw,ht'⟩ := finite_part hD ha hd ht
  have hx0 := (hx' x).mpr ⟨by rw [mem_closedBall,dist_comm,dist_eq_norm],hx⟩
  have hz : ‖(d:ℂ) * node a x‖ = 1 := by
    rw [norm_mul,Complex.norm_of_nonneg hd.le,node,norm_inv]
    exact mul_inv_cancel₀ hd.ne'
  have hr := selected_real_of_covers hd hw ht'
    (h s fun z hz' => ((hx' z).mp hz').2) hx0 hz
  simp only [node,map_inv₀,map_sub,Complex.conj_ofReal,inv_inj,sub_right_inj] at hr
  have e := congrArg Complex.im hr
  rw [Complex.conj_im] at e
  linarith

theorem all_real {D : ℂ → ℂ} {b : ℕ → ℂ} {a : ℝ}
    (hD : Differentiable ℂ D) (ha : D a ≠ 0) (hs : Germ D a b)
    (h : Minors a b) (x : ℂ) (hx : D x = 0) : x.im = 0 :=
  all_real_of_covers hD ha hs (h.coversZeros D) x hx

def part (a d : ℝ) (w : ℂ → ℕ) (m : ℕ) (x : ℂ) : ℝ :=
  ((w x:ℂ) * weight a (node a x) * ((d:ℂ)*node a x)^m).re

theorem unfiltered_limit {a d : ℝ} {b : ℕ → ℂ} {s : Finset ℂ} {w : ℂ → ℕ}
    (hd : 0 < d)
    (ht : Tendsto (fun m => (d:ℂ)^(m+1) * (b m - terms a s w m)) atTop (𝓝 0)) :
    Tendsto (fun m => d^m * ((b m).re - a*(b (m+1)).re) -
        ∑ x ∈ s, part a d w m x) atTop (𝓝 0) := by
  have he := (Complex.continuous_re.tendsto _).comp (row_error hd ht 1 (fun _ => 1))
  rw [Complex.zero_re] at he
  apply he.congr' (.of_forall fun m => ?_)
  simp only [Function.comp_def,Complex.sub_re,Complex.re_sum,part]
  have hr (x : ℂ) : read 1 (fun _ => 1) x = 1 := by simp [read]
  simp only [hr,one_pow,mul_one,← Complex.ofReal_pow,Complex.re_ofReal_mul]
  rw [← Q,Q_real]
  simp

theorem real_part (a d : ℝ) (w : ℂ → ℕ) (m : ℕ) {x : ℂ} (hi : x.im = 0) (hx : x.re < a) :
    part a d w m x =
      (w x:ℝ) * (-x.re * ((a-x.re)⁻¹)^2) * (d*(a-x.re)⁻¹)^m := by
  have he : node a x = (((a-x.re)⁻¹:ℝ):ℂ) := by
    rw [node,Complex.ofReal_inv,Complex.ofReal_sub]
    congr 2
    exact Complex.ext rfl hi
  have hw : (a-x.re)⁻¹ - a * ((a-x.re)⁻¹)^2 = -x.re*((a-x.re)⁻¹)^2 := by
    have hn := (sub_pos.mpr hx).ne'
    field_simp
    ring
  rw [← hw,part,weight,he]
  conv_rhs => rw [← Complex.ofReal_re ((w x:ℝ) * _ * _)]
  push_cast
  rfl

theorem unfiltered_detect {a d : ℝ} {b : ℕ → ℂ} {s : Finset ℂ} {w : ℂ → ℕ}
    (hd : 0 < d) (hw : ∀ x ∈ s, 0 < w x)
    (ht : Tendsto (fun m => (d:ℂ)^(m+1) * (b m - terms a s w m)) atTop (𝓝 0))
    (h : Unfiltered a b) {x : ℂ} (hx : x ∈ s) (he : d = a-x.re)
    (hall : ∀ y ∈ s, y.im = 0 ∧ x.re ≤ y.re ∧ y.re < a) : x.re ≤ 0 := by
  by_contra! hp
  let c := (w x:ℝ) * (-x.re * ((a-x.re)⁻¹)^2)
  have ha : 0 < a - x.re := by rwa [← he]
  have hc : c < 0 := mul_neg_of_pos_of_neg (by exact_mod_cast hw x hx)
    (mul_neg_of_neg_of_pos (neg_neg_of_pos hp) (by positivity))
  classical
  have hb (m : ℕ) : ∑ y ∈ s, part a d w m y ≤ c := by
    have heq : part a d w m x = c := by
      rw [real_part _ _ _ _ (hall x hx).1 (hall x hx).2.2,he,
        mul_inv_cancel₀ ha.ne',one_pow,mul_one]
    rw [← sum_erase_add _ _ hx,heq]
    apply add_le_of_nonpos_left
    apply sum_nonpos
    intro y hye
    have hy := (mem_erase.mp hye).2
    obtain ⟨hi,hl,hr⟩ := hall y hy
    rw [real_part _ _ _ _ hi hr]
    have hp' := hp.trans_le hl
    have hd' := sub_pos.mpr hr
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by positivity)
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hp'.le) (sq_nonneg _))) (by positivity)
  obtain ⟨M,hM⟩ := eventually_atTop.mp ((unfiltered_limit hd ht).eventually
    (gt_mem_nhds (neg_pos.mpr hc)))
  obtain ⟨m,hm,h0⟩ := h M
  have h1 : d^m * ((b m).re - a*(b (m+1)).re) - ∑ y ∈ s, part a d w m y < -c := hM m hm
  linarith [hb m,mul_nonneg (pow_nonneg hd.le m) h0]

end FieldTarget.NewtonReview.SquareTest
end

#print axioms FieldTarget.NewtonReview.SquareTest.all_real
#print axioms FieldTarget.NewtonReview.SquareTest.unfiltered_detect
