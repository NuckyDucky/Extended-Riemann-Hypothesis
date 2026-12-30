import SectorPrice

/-! ## Transport convex holdings and angular charges

Uses the OpenAI math plane and price API, revision
0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.
-/
noncomputable section
namespace OrbArithmetic.Sectors
open Filter Real NumberField FieldTarget MeasureTheory
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.ExtendedRiemannHypothesis
open Primes Activation Activation.Extraction
open OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror (reflY reflY_zero reflY_one reflY_symm reflY_reflY reflY_eq)
open scoped Classical RealInnerProductSpace Topology
set_option linter.concreteInstances false
set_option maxRecDepth 5000
set_option maxHeartbeats 950000

lemma sites (C : Cell) :
    convexHull ℝ ((C.vertices.image reflY : Finset Plane) : Set Plane) = reflY '' (C : Set Plane) := by
  rw [Finset.coe_image]
  change convexHull ℝ (reflY.toLinearEquiv.toLinearMap '' _) = _
  rw [← LinearMap.image_convexHull,Cell.convexHull_vertices]
  rfl

def flipCell (C : Cell) : Cell :=
  ⟨reflY '' (C : Set Plane), ⟨0,C.zero_mem,map_zero _⟩,_,sites C⟩

lemma flip_support (C : Cell) (P : Plane) :
    (flipCell C).support P = C.support (reflY P) := by
  rw [Cell.support_of_convexHull _ _ (C.vertices_nonempty.image reflY) (sites C),C.support_eq]
  simp only [Finset.sup'_image,Function.comp_apply,adjoint]

variable {E X : Type} {V : View Plane E} {u : Plane} {x : E → X}

lemma reflect_has (h : V.Has u x) : (V.map reflY).Has (reflY u) x :=
  fun _ _ e => h (e _ rfl)

lemma reflect_holds (h : V.Holds u x) : (V.map reflY).Holds (reflY u) x := by
  induction h with
  | actual h => exact (reflect_has h).holds
  | combine _ _ hz hx hy => exact hx.combine hy hz
  | segment _ _ ha hb hab hs ht =>
    rw [map_add,map_smul,map_smul]
    exact hs.segment ht ha hb hab

lemma center_holds (h : V.center.Holds u x) : (V.map reflY).center.Holds (reflY u) x := by
  rw [← View.map_center _ _ (map_zero _)]
  exact reflect_holds h

lemma reflect_on {C : Cell} (h : V.center.HoldsOn C x) :
    (V.map reflY).center.HoldsOn (flipCell C) x := by
  rintro _ ⟨v,hv,rfl⟩
  exact center_holds (h v hv)

lemma reflect_integral (C : Cell) (a : ℝ) :
    (∫ P : Plane, max (a*P 0 - (flipCell C).support P) 0 ∂angular) =
    ∫ P : Plane, max (a*P 0 - C.support P) 0 ∂angular := by
  simp_rw [flip_support]
  exact (measurePreserving_angular reflY).integral_comp
    reflY.toHomeomorph.measurableEmbedding (fun u => max (a*u 0-C.support u) 0)

#print axioms flip_support
#print axioms center_holds
#print axioms reflect_on
#print axioms reflect_integral
end OrbArithmetic.Sectors
