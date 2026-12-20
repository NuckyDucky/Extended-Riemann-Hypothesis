import HelixNegativeBars

/-! From actual negative grids to visit sets. -/
noncomputable section
namespace FieldTarget.CylinderThesis.Ellipse.Corners.Census
open Finset ArithmeticFunction
variable {N d m t : ℕ}


open Crossing
variable {k : ℕ} {ps : List ℕ}

/-- Recover the visit set directly from the mass at the start and after
one step on each axis. The inverse uses the known negative class. -/
def gridBars (k : ℕ) (g : GridRead d) : Finset (Fin (d+k)) :=
  markBars k (liftExp (estimated g),0)

theorem gridBars_draw (hi : independent ps) (hn : 0 < N) {r : Mark ps.length}
    (hr : r ∈ marks ps.length N) (k : ℕ) :
    gridBars k (draw N r) = markBars k r := by
  obtain ⟨m,e,_,hf,hm,rfl⟩ := from_mark hi hn hr
  have hh : mass (scale ps e*m) ≠ 0 := by rw [hm];positivity
  rw [gridBars,draw_eq hi hf e hm,estimated_eq hi hf e hh]
  rfl

theorem negative_mark (hi : independent ps) {g : GridRead ps.length}
    (hg : g ∈ shade ps (2*3^k) (· < 0)) :
    ∃ r ∈ fixedClass ps.length (3^k) 2,
      draw (2*3^k) r = g ∧ gridBars k g = markBars k r := by
  rw [shade_image hi (by positivity)] at hg
  obtain ⟨r,hr,rfl⟩ := hg
  exact ⟨r,by rwa [← colored_neg],rfl,gridBars_draw hi (by positivity) hr.1 k⟩

theorem gridBars_inj (hi : independent ps) (k : ℕ) :
    Set.InjOn (gridBars k) (shade ps (2*3^k) (· < 0)) := by
  intro f hf g hg he
  obtain ⟨r,hr,rfl,hf⟩ := negative_mark hi hf
  obtain ⟨s,hs,rfl,hg⟩ := negative_mark hi hg
  rw [hf,hg] at he
  exact congrArg (draw _) (neg_inj _ _ hr hs he)

theorem gridBars_image (hi : independent ps) (k : ℕ) :
    gridBars k '' shade ps (2*3^k) (· < 0) =
      ↑(powersetCard ps.length (univ : Finset (Fin (ps.length+k)))) := by
  rw [shade_image hi (by positivity),Set.image_image,← neg_image,colored_neg]
  apply Set.image_congr
  intro r hr
  rw [← colored_neg] at hr
  exact gridBars_draw hi (by positivity) hr.1 _

/-- The count refines to a bijection, including noncentral layers. -/
theorem paint_bijection (hi : independent ps) (k : ℕ) :
    Set.BijOn (gridBars k) (shade ps (2*3^k) (· < 0))
      ↑(powersetCard ps.length (univ : Finset (Fin (ps.length+k)))) := by
  rw [← gridBars_image hi k]
  exact (gridBars_inj hi k).bijOn_image

#print axioms gridBars_draw
#print axioms gridBars_inj
#print axioms gridBars_image
#print axioms paint_bijection
end FieldTarget.CylinderThesis.Ellipse.Corners.Census
