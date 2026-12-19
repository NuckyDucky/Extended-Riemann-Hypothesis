import HelixSplitCount

/-! Classify a grid by its residual color, recovered solely from its
observations. Its sign need not be the sign at the origin of the grid. -/
noncomputable section
namespace FieldTarget.CylinderThesis.Ellipse.Corners.Census
open Crossing
variable {ps : List ℕ} {d N : ℕ}

def observedMass (v : ℤ × ℤ) := v.1 + 2*v.2

def estimated (g : GridRead d) :=
  let H := observedMass (g (fun _ => 0))
  infer H (fun i => observedMass (g (oneAt i)) - H)

def color (g : GridRead d) :=
  let e := estimated g
  let k := step (chooseStep e)
  factor (fun i => e i + k i) * ((g k).1 - (g k).2)

theorem estimated_eq (hi : independent ps) {m : ℤ} (hf : free ps m)
    (e : Fin ps.length → ℕ) (hm : mass (scale ps e*m) ≠ 0) :
    estimated (observe ps (scale ps e*m)) = e := by
  have ha (n : ℤ) : observedMass (observe ps n (fun _ => 0)) = mass n := by
    simp [observe,scale,observedMass,pair,mass]
  have hb (n : ℤ) (i : Fin ps.length) :
      observedMass (observe ps n (oneAt i)) = mass (ps.get i*n) := by
    rw [observe,one_step]
    rfl
  simp only [estimated,ha,hb]
  exact infer_eq hi hf e hm

theorem color_draw (hi : independent ps) (hN : 0 < N) {r : Mark ps.length}
    (hr : r ∈ marks ps.length N) : color (draw N r) = r.2 := by
  obtain ⟨m,e,_,hf,hm,rfl⟩ := from_mark hi hN hr
  rw [draw_eq hi hf e hm]
  have hh : mass (scale ps e*m) ≠ 0 := by rw [hm]; positivity
  simp only [color,estimated_eq hi hf e hh]
  let k := step (chooseStep e)
  change factor (fun i => e i + k i) * diff (scale ps k*(scale ps e*m)) = diff m
  rw [(after hi hf e k).1,← mul_assoc,← sq,recover_sign,one_mul]

def shade (ps : List ℕ) (N : ℕ) (P : ℤ → Prop) :=
  {g ∈ grids ps N | P (color g)}

def subsetMarks (d N : ℕ) (P : ℤ → Prop) := {r ∈ marks d N | P r.2}

theorem shade_image (hi : independent ps) (hN : 0 < N) (P : ℤ → Prop) :
    shade ps N P = draw N '' subsetMarks ps.length N P := by
  rw [shade,grids_image hi hN]
  ext g
  constructor
  · rintro ⟨⟨r,hr,rfl⟩,h⟩
    rw [color_draw hi hN hr] at h
    exact ⟨r,⟨hr,h⟩,rfl⟩
  · rintro ⟨r,⟨hr,h⟩,rfl⟩
    exact ⟨⟨r,hr,rfl⟩,by rwa [color_draw hi hN hr]⟩

theorem shade_count (hi : independent ps) (hN : 0 < N) (P : ℤ → Prop) :
    (shade ps N P).ncard = (subsetMarks ps.length N P).ncard := by
  rw [shade_image hi hN]
  exact ((marks_injective hi hN).mono (show subsetMarks ps.length N P ⊆ marks ps.length N
    from fun _ h => h.1)).ncard_image

theorem zero_shade (hi : independent ps) (hN : 0 < N) :
    shade ps N (· = 0) = silent ps N := by
  rw [shade_image hi hN,silent_image hi hN]
  rfl

#print axioms color_draw
#print axioms shade_count
#print axioms zero_shade
end FieldTarget.CylinderThesis.Ellipse.Corners.Census
