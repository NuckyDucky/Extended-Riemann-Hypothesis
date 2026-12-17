import LiuAverageResidue
import LiuAverageEdge
import Mathlib.Analysis.Calculus.Deriv.Shift

/-! An exact test for the proposed rectangle method. A shared zero
in the two functions cannot be removed by the cylinder coefficient.
This is a statement about the continuation of the series. -/
noncomputable section
namespace FieldTarget.LiuAverage
open Filter Topology LiuPrime DirichletCharacter

theorem log_pair_iff {r a H : ℝ} (hr : 0 < r) (ha : 0 < a) (hH : 0 < H)
    {c : ℕ → ℝ} {f g : ℂ → ℂ} {u v : ℂ}
    (hf : Differentiable ℂ f) (hg : Differentiable ℂ g) (hf0 : f 0 ≠ 0) (hg0 : g 0 ≠ 0)
    (horders : ∀ m n : ℕ, u * m + v * n = 0 → m = 0 ∧ n = 0)
    (hn : ∀ z : ℂ, 0 < z.re → f z ≠ 0 ∧ g z ≠ 0)
    (he : ∀ z : ℂ, 0 < z.re →
      regular c z = -u * (deriv f z / f z) - v * (deriv g z / g z)) :
    extendsOn c r a H ↔ ∀ z ∈ rectangle r a H, f z ≠ 0 ∧ g z ≠ 0 := by
  constructor
  · rintro ⟨F,hF,hb⟩
    let R := rectangle r a H
    let G := fun z => F z*f z*g z + u*deriv f z*g z + v*deriv g z*f z
    have hd : DifferentiableOn ℂ G R :=
      (((hF.mul hf.differentiableOn).mul hg.differentiableOn).add
        ((hf.deriv.differentiableOn.const_mul u).mul hg.differentiableOn)).add
        ((hg.deriv.differentiableOn.const_mul v).mul hf.differentiableOn)
    have h0 : Set.EqOn G 0 (interior R) := by
      apply right_edge_zero hr ha hH hd
      intro t ht
      have hx : 0 < (point a t).re := by simp [point,ha]
      obtain ⟨h1,h2⟩ := hn _ hx
      unfold G
      rw [hb t ht,he _ hx]
      field_simp
      ring
    intro z hz
    obtain ⟨m,n,hm,hn,hx⟩ := order_constraint hf hg hf0 hg0 (rect_acc hr ha hH hz)
      ((hF.continuousOn z hz).mono interior_subset) (u:=u) (v:=v) (fun w hw => h0 hw)
    obtain ⟨hm',hn'⟩ := horders m n hx
    exact ⟨hm.mp hm',hn.mp hn'⟩
  · intro h
    refine ⟨fun z => -u * (deriv f z / f z) - v * (deriv g z / g z),?_,?_⟩
    · exact ((hf.deriv.differentiableOn.div hf.differentiableOn
        (fun z hz => (h z hz).1)).const_mul _).sub
        ((hg.deriv.differentiableOn.div hg.differentiableOn
        (fun z hz => (h z hz).2)).const_mul _)
    · intro t _
      exact (he _ (by simp [point,ha])).symm

theorem pole_right {z : ℂ} (hz : 0 < z.re) : poleRemoved (1+z) ≠ 0 := by
  have h : 1 < (1+z).re := by simp [hz]
  have he : 1+z ≠ 1 := by intro he; simp [he] at h
  rw [poleRemoved,Function.update_of_ne he]
  exact mul_ne_zero (sub_ne_zero.mpr he) (riemannZeta_ne_zero_of_one_lt_re h)

theorem rational_rect_iff {r a H : ℝ} (hr : 0 < r) (ha : 0 < a) (hH : 0 < H) :
    extendsOn rational r a H ↔ ∀ z ∈ rectangle r a H, poleRemoved (1+z) ≠ 0 := by
  have hf : Differentiable ℂ (fun z => poleRemoved (1+z)) := entire_removed.comp (by fun_prop)
  have h := log_pair_iff hr ha hH (c:=rational) (u:=1) (v:=quadraticFactor) hf
    (differentiable_const (1:ℂ)) (by simp [poleRemoved]) one_ne_zero
    (fun m n e => quadratic_orders (by simpa using e)) (fun _ hz => ⟨pole_right hz,one_ne_zero⟩)
    (by
      intro z hz
      rw [rational_regular hz,deriv_comp_const_add,deriv_const]
      ring)
  simpa using h

theorem twist_rect_iff {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N} {s : ℕ → ℝ}
    (hχ : ∀ n : ℕ, (s n:ℂ) = χ n) (hne : χ ≠ 1)
    {r a H : ℝ} (hr : 0 < r) (ha : 0 < a) (hH : 0 < H) :
    extendsOn (twist quadraticFactor s) r a H ↔
      ∀ z ∈ rectangle r a H, poleRemoved (1+z) ≠ 0 ∧ LFunction χ (1+z) ≠ 0 := by
  have hf : Differentiable ℂ (fun z => poleRemoved (1+z)) := entire_removed.comp (by fun_prop)
  have hg : Differentiable ℂ (fun z => LFunction χ (1+z)) :=
    (differentiable_LFunction hne).comp (by fun_prop)
  refine log_pair_iff hr ha hH (u:=1) (v:=quadraticFactor) hf hg (by simp [poleRemoved])
    (by simpa using LFunction_apply_one_ne_zero hne) (fun m n e => quadratic_orders
      (by simpa using e)) ?_ ?_
  · intro z hz
    exact ⟨pole_right hz,LFunction_ne_zero_of_one_le_re χ (Or.inl hne)
      (by simpa using hz.le)⟩
  · intro z hz
    rw [twist_regular quadraticFactor hχ hz,rational_regular hz,
      deriv_comp_const_add,deriv_comp_const_add]
    ring

theorem rectangle23_iff {r a H : ℝ} (hr : 0 < r) (ha : 0 < a) (hH : 0 < H) :
    extendsOn (twist quadraticFactor sign23) r a H ↔
      ∀ z ∈ rectangle r a H, poleRemoved (1+z) ≠ 0 ∧ LFunction chi23 (1+z) ≠ 0 :=
  twist_rect_iff sign23_character chi23_ne_one hr ha hH

end FieldTarget.LiuAverage
end
#print axioms FieldTarget.LiuAverage.rational_rect_iff
#print axioms FieldTarget.LiuAverage.rectangle23_iff
