import WidthOffer
import OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.Strip
import OAI.NumberTheory.ExtendedRiemannHypothesis.Angular.Width
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Envelope.Wire

/-! ## Reflect the price along with the observation sites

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

@[simp] lemma axis_fixed : reflY axis = axis := reflY_eq (by simp [axis])
@[simp] lemma final_fixed : reflY finalSite = finalSite := by simp [finalSite]
lemma adjoint (x y : Plane) : ⟪reflY x,y⟫ = ⟪x,reflY y⟫ := by
  simpa using reflY.inner_map_map x (reflY y)

lemma flat_flip {s : Finset Plane} (h : s.Nonempty) :
    Flat.width (s.image reflY) = Flat.width s := by
  rw [width_eq_angular (h.image _),width_eq_angular h]
  simp only [Finset.sup'_image,Function.comp_apply,adjoint]
  exact (measurePreserving_angular reflY).integral_comp
    reflY.toHomeomorph.measurableEmbedding (fun u => s.sup' h (fun v => ⟪v,u⟫))

variable {k : Type} [Field k]

def mirror (p : ColdPrice k) : ColdPrice k where
  toFlexPrice := p.toFlexPrice.onSites reflY
  width_nonneg := p.width_nonneg
  width_singleton := p.width_singleton
  direct := by
    intro X _ I _ s L T hs hL block
    change p.val (L.map reflY) (∑ i, T i) =
      soft (Flat.width s) (fun i => p.val (L.map reflY) (T i))
    rw [← flat_flip hs]
    apply p.direct (hs.image _)
    · rw [Layout.supp_map]
      rintro _ ⟨x,hx,rfl⟩
      exact Finset.mem_image_of_mem _ (hL hx)
    · intro u hu i j x y rel hx hy
      obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hu
      exact block a ha i j x y (rel a rfl) hx hy
  hom := by
    intro X _ L T a ha
    change p.val ((L.map (a • ·)).map reflY) T = scaleBot a (p.val (L.map reflY) T)
    rw [← p.hom (L.map reflY) T ha,← Layout.map_comp,← Layout.map_comp]
    congr 2
    ext x
    simp

lemma center (p : ColdPrice k) {E : Type} [Finite E] (V : View Plane E) :
    (mirror p).center V = p.center (V.map reflY) := by
  unfold Price.center
  rw [← View.map_center V reflY (map_zero _), Price.cost_map]
  rfl

#print axioms flat_flip
#print axioms mirror
#print axioms center
end OrbArithmetic.Sectors
