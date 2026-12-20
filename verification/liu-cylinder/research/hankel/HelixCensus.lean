import HelixMarks

/-! Knowing every lattice pair recovers the exponents and the residual
signed count. Thus changing the primes at fixed dimension preserves the
number of full patterns at each fixed positive mass. -/
noncomputable section
namespace FieldTarget.CylinderThesis.Ellipse.Corners.Census
open Crossing

theorem exponents_eq {ps : List ℕ} {x y : ℤ}
    (h : observe ps x = observe ps y) :
    infer (mass x) (rises ps x) = infer (mass y) (rises ps y) := by
  have h₀ : pair x = pair y := by simpa [observe,scale] using congrFun h (fun _ => 0)
  have hm := (same_channels h₀).1
  have hr : rises ps x = rises ps y := by
    funext i
    have hh := congrFun h (oneAt i)
    rw [observe,observe,one_step] at hh
    exact congrArg₂ (fun a b : ℤ => a-b) (same_channels hh).1 hm
  rw [hm,hr]

theorem marks_injective {ps : List ℕ} (hi : independent ps) {N : ℕ} (hN : 0 < N) :
    Set.InjOn (draw N) (marks ps.length N) := by
  intro r hr s hs he
  obtain ⟨a,e,_,ha,ma,rfl⟩ := from_mark hi hN hr
  obtain ⟨b,f,_,hb,mb,rfl⟩ := from_mark hi hN hs
  rw [draw_eq hi ha e ma,draw_eq hi hb f mb] at he
  have hv := exponents_eq he
  have hn : 2*(N:ℤ) ≠ 0 := by positivity
  rw [infer_eq hi ha e (ma.symm ▸ hn),infer_eq hi hb f (mb.symm ▸ hn)] at hv
  subst f
  let k := step (chooseStep e)
  have hd := (same_channels (congrFun he k)).2
  rw [(after hi ha e k).1,(after hi hb e k).1] at hd
  have hpos : factor (fun i => e i + k i) ≠ 0 := by
    intro h
    have hh := recover_sign e
    rw [h] at hh
    norm_num at hh
  exact Prod.ext rfl (mul_left_cancel₀ hpos hd)

def total (d N : ℕ) := (marks d N).ncard

theorem grids_count {ps : List ℕ} (hi : independent ps) {N : ℕ} (hN : 0 < N) :
    (grids ps N).ncard = total ps.length N := by
  rw [grids_image hi hN,(marks_injective hi hN).ncard_image]
  rfl

theorem change_axes {ps qs : List ℕ} (hi : independent ps) (hj : independent qs)
    (he : ps.length = qs.length) {N : ℕ} (hN : 0 < N) :
    (grids ps N).ncard = (grids qs N).ncard := by
  rw [grids_count hi hN,grids_count hj hN,he]

#print axioms marks_injective
#print axioms grids_count
#print axioms change_axes
end FieldTarget.CylinderThesis.Ellipse.Corners.Census
