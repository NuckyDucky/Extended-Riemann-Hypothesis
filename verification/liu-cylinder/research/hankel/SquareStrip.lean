import SquareTriangle
/-! The unrestricted common shift suffices in the strip.
Only the three real polynomial squares p², q², (p+q)² are tested at once. -/
noncomputable section
namespace FieldTarget.NewtonReview.SquareTest
open Finset Filter Topology
open scoped ComplexConjugate

open NumberField ArtinPrimitiveRootsConjecture Metric

theorem triangle_sign {a d : ℝ} {b : ℕ → ℂ} {s : Finset ℂ} {w : ℂ → ℕ}
    (hd : 0 < d) (hw : ∀ x ∈ s, 0 < w x)
    (ht : Tendsto (fun m => (d:ℂ)^(m+1) * (b m - terms a s w m)) atTop (𝓝 0))
    (hl : Triangles a b) {x : ℂ} (hx : x ∈ s) (ha : x.re < a)
    (he : d = ‖(a:ℂ)-x‖) (hz : ‖(d:ℂ)*node a x‖ = 1) :
    x.im = 0 ∧ x.re ≤ 0 := by
  classical
  let z := node a x
  have hne : (a:ℂ) - x ≠ 0 := by
    intro e
    rw [he,e,norm_zero] at hd
    exact (lt_irrefl _ hd)
  have hn : z ≠ 0 := inv_ne_zero hne
  obtain ⟨N,hN⟩ := select_pair (s.image (node a)) z
  obtain ⟨p,hp⟩ := hN 1
  obtain ⟨q,hq⟩ := hN probe
  choose n hn' hwin using hl N p q
  obtain ⟨u,f,hu,hu1,hf,hph⟩ := phase_any hz n
  have hm : Tendsto (fun j => n (f j)) atTop atTop :=
    tendsto_atTop_mono (fun j => hn' (f j)) hf.tendsto_atTop
  have h1 := projection hd hw ht hx hm hph (v:=p) (c:=1) (N:=N) hp
    (fun j => (hwin (f j)).1)
  have h2 := projection hd hw ht hx hm hph (v:=q) (c:=probe) (N:=N) hq
    (fun j => (hwin (f j)).2.1)
  have h3 := projection hd hw ht hx hm hph (v:=p+q) (c:=1+probe) (N:=N)
    (add_isolates hp hq) (fun j => (hwin (f j)).2.2)
  have hr : conj (node a x) = node a x := by
    by_contra h
    have hzero := triangle_zero (w:=weight a (node a x) * u)
      (by simpa only [mark,ite_eq_right h,add_zero] using h1)
      (by simpa only [mark,ite_eq_right h,add_zero] using h2)
      (by simpa only [mark,ite_eq_right h,add_zero] using h3)
    exact h (real_and_sign (a:=a) (z:=node a x) hn hu (fun e => (h e).elim) (by intro c; rw [hzero,zero_mul,Complex.zero_re])).1
  have hpos := hu1 (positive_phase ha he hr)
  refine locate hne hr ?_
  rw [hpos,mark,ite_eq_left hr,map_one,mul_one] at h1
  norm_num [Complex.mul_re,pow_two] at h1
  linarith

theorem left_zeros {D : ℂ → ℂ} {b : ℕ → ℂ} {a : ℝ}
    (hD : Differentiable ℂ D) (ha : D a ≠ 0) (hs : Germ D a b)
    (h : Triangles a b) (x : ℂ) (hx : D x = 0) (hleft : x.re < a) :
    x.im = 0 ∧ x.re ≤ 0 := by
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
  exact triangle_sign hd hw ht' h hx0 hleft rfl hz

theorem square_left {s : ℂ} (hl : 0 < s.re) (hr : s.re < 1) :
    ((s-1/2)^2).re < 1/4 := by
  norm_num [pow_two,Complex.mul_re,Complex.sub_re,Complex.div_re,Complex.div_im]
  nlinarith [mul_pos hl (sub_pos.mpr hr),sq_nonneg s.im]

theorem strip {F : ℂ → ℂ} {b : ℕ → ℂ} {a : ℝ}
    (hF : Differentiable ℂ F) (ha : F a ≠ 0) (hs : Germ F a b)
    (h : Triangles a b) (he : 1/4 ≤ a) {s : ℂ}
    (hl : 0 < s.re) (hr : s.re < 1) (hz : F ((s-1/2)^2) = 0) : s.re = 1/2 := by
  obtain ⟨hi,hr'⟩ := left_zeros hF ha hs h _ hz ((square_left hl hr).trans_le he)
  let w : ℂ := s - 1/2
  change (w^2).im = 0 at hi
  change (w^2).re ≤ 0 at hr'
  rw [pow_two,Complex.mul_im] at hi
  rw [pow_two,Complex.mul_re] at hr'
  have hzero : w.re * w.im = 0 := by nlinarith
  have hw : w.re = 0 := by
    rcases mul_eq_zero.mp hzero with h'|h'
    · exact h'
    · rw [h'] at hr'
      nlinarith
  simpa [w,sub_eq_zero] using hw


variable (K : Type) [Field K] [NumberField K]

theorem field_at {a : ℝ} (ha : 1/4 ≤ a) (hn : D K a ≠ 0)
    (h : Triangles a (sequence (D K) a)) : DedekindZetaRH K := by
  rw [dedekindZetaRH_iff_strip (mixedThetaContinuation_isDedekind K)]
  intro s hl hr hz
  exact strip (entireD K) hn (germ_of_entire (entireD K) hn) h ha hl hr (match_zero K s hl hr hz)

theorem field_of_triangles (h : Triangles (1/4) (reading K)) : DedekindZetaRH K :=
  field_at K le_rfl (at_quarter K) h

theorem statement_of_triangles
    (h : ∀ (L : Type) [Field L] [NumberField L], Triangles (1/4) (reading L)) :
    _root_.ExtendedRiemannHypothesis.Statement :=
  fun L _ _ => (PaintBlock.entire_iff_field L).mpr (field_of_triangles L (h L))

theorem cylinder_of_triangles (h : Triangles (1/4) (reading K)) (B : ℕ → ℕ) :
    ∃ᶠ j : ℕ in atTop, Newton.GramLists K B (Newton.center j) (Newton.radius j) :=
  ((Newton.field_iff_finite K B).mp (field_of_triangles K h)).mono fun j =>
    (Newton.lists_iff_gram K B (Newton.geometry j).1 (Newton.geometry j).2.1).mp

end FieldTarget.NewtonReview.SquareTest
end

#print axioms FieldTarget.NewtonReview.SquareTest.statement_of_triangles
#print axioms FieldTarget.NewtonReview.SquareTest.cylinder_of_triangles
