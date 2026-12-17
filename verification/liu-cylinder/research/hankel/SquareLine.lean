import SquareCriterion
import LiuNewtonCylinder

/-! The centered square test, without a global sum over the spectrum.
The field corollary lists the correspondence and sign inputs explicitly. -/
noncomputable section
namespace FieldTarget.NewtonReview.SquareTest
open Finset Filter Topology
open scoped ComplexConjugate

open Metric NumberField ArtinPrimitiveRootsConjecture

/-- Ordinary local Taylor coefficients of D'/D at a-z. -/
def Germ (D : ℂ → ℂ) (a : ℝ) (b : ℕ → ℂ) : Prop :=
  ∀ᶠ z : ℂ in 𝓝 0, HasSum (fun n => b n * z^n) (logDeriv D (a-z))

theorem locate {x : ℂ} {a : ℝ} (hne : (a:ℂ) - x ≠ 0)
    (hr : conj (node a x) = node a x)
    (hp : 0 ≤ (weight a (node a x)).re) : x.im = 0 ∧ x.re ≤ 0 := by
  have hm : (node a x).im = 0 := by
    have := congrArg Complex.im hr
    rw [Complex.conj_im] at this
    linarith
  have hn : node a x ≠ 0 := inv_ne_zero hne
  have hn' : (node a x).re ≠ 0 := fun h => hn (Complex.ext h hm)
  have hr' : conj x = x := by
    simp only [node,map_inv₀,map_sub,Complex.conj_ofReal,inv_inj,sub_right_inj] at hr
    exact hr
  have hx : x.im = 0 := by
    have hh := congrArg Complex.im hr'
    rw [Complex.conj_im] at hh
    linarith
  refine ⟨hx,?_⟩
  have he : weight a (node a x) = -x * (node a x)^2 := by
    unfold weight node
    field_simp
    ring
  rw [he] at hp
  simp only [pow_two,Complex.mul_re,Complex.neg_re,Complex.neg_im,hx,hm,neg_zero,zero_mul,sub_zero] at hp
  exact neg_nonneg.mp (nonneg_of_mul_nonneg_left hp (by rw [← sq]; exact sq_pos_of_ne_zero hn'))

theorem zeros {D : ℂ → ℂ} {b : ℕ → ℂ} {a : ℝ}
    (hD : Differentiable ℂ D) (ha : D a ≠ 0) (hs : Germ D a b)
    (h : Late a b) (x : ℂ) (hx : D x = 0) : x.im = 0 ∧ x.re ≤ 0 := by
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
  obtain ⟨u,hu,hr,hp⟩ := tested hd hw ht' h hx0 hz
  exact (real_and_sign (inv_ne_zero hne) hu hr hp).elim (locate hne)

theorem critical {D : ℂ → ℂ} {b : ℕ → ℂ} {a : ℝ}
    (hD : Differentiable ℂ D) (ha : D a ≠ 0) (hs : Germ D a b)
    (h : Late a b) {s : ℂ} (hz : D ((s - 1/2)^2) = 0) : s.re = 1/2 := by
  obtain ⟨hi,hr⟩ := zeros hD ha hs h _ hz
  let w : ℂ := s - 1/2
  change (w^2).im = 0 at hi
  change (w^2).re ≤ 0 at hr
  rw [pow_two,Complex.mul_im] at hi
  rw [pow_two,Complex.mul_re] at hr
  have hzero : w.re * w.im = 0 := by nlinarith
  have hw : w.re = 0 := by
    rcases mul_eq_zero.mp hzero with h'|h'
    · exact h'
    · rw [h'] at hr
      nlinarith
  simpa [w,sub_eq_zero] using hw

theorem field (K : Type) [Field K] [NumberField K]
    {Z D : ℂ → ℂ} {b : ℕ → ℂ} {a : ℝ} (hZ : IsDedekindZeta K Z)
    (hD : Differentiable ℂ D) (ha : D a ≠ 0) (hs : Germ D a b)
    (correspond : ∀ s : ℂ, 0 < s.re → s.re < 1 → Z s = 0 → D ((s - 1/2)^2) = 0)
    (h : Late a b) : DedekindZetaRH K := by
  rw [dedekindZetaRH_iff_strip hZ]
  exact fun s h₁ h₂ h₃ => critical hD ha hs h (correspond s h₁ h₂ h₃)

end FieldTarget.NewtonReview.SquareTest
end

#print axioms FieldTarget.NewtonReview.SquareTest.critical
#print axioms FieldTarget.NewtonReview.SquareTest.field
