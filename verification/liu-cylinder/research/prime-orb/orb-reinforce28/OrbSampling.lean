module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.ProductFormula

/-!
## One sample per place, even for repeated observations

The two compatibility statements are from OpenAI math, Price/Sampling,
revision 0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.
The weighted statement allows repeated places, requires only a unit total
coefficient per place, and uses exactly the same sample at every repeat.
It assumes ProductFormulaAt. It does not manufacture a product formula.
-/

@[expose] public section
noncomputable section

open scoped Classical
open OAI.NumberTheory.Transcendence Tensor Arith
open OAI.NumberTheory.ExtendedRiemannHypothesis

namespace PrimeOrb.PlaceSum
variable {I U : Type} [Fintype I] [Fintype U]

/-- Negative weights are allowed. After grouping, only the total
coefficient over each fibre matters. -/
theorem grouped [DecidableEq U] (f : I → U) (w : I → ℝ)
    (h : ∀ u, (∑ j, if f j = u then w j else 0) = 1) (F : U → ℝ) :
    (∑ j, w j * F (f j)) = ∑ u, F u := by
  calc
    _ = ∑ j, ∑ u, (if f j = u then w j else 0) * F u := by
      apply Finset.sum_congr rfl
      intro j _
      simp [ite_mul]
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro u _
      rw [← Finset.sum_mul,h,one_mul]

theorem coherent {U : Type} {B : U → Type*} (P : ∀ u, B u)
    {u v : U} (e : u = v) : HEq (P u) (P v) := by
  cases e
  rfl

end PrimeOrb.PlaceSum

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.ColdPrice
variable {K A X : Type} [Field K] [NumberField K] [Field A] [Finite X]

theorem ProductFormulaAt.weighted {H : ColdPrice A} {i : K →+* A}
    (h : H.ProductFormulaAt i) (L : Layout Plane X) {T : X → K}
    (hn : T ≠ 0) (hi : ∀ x, IsIntegral ℤ (T x)) {I : Type} [Fintype I]
    (v : I → FinPlace K) (w : I → ℝ)
    (hw : ∀ j, (∑ k, if v k = v j then w k else 0) = 1) {t : ℝ} (ht : 0 < t) :
    ∃ P : ∀ j, Sample H i t (v j),
      (∀ j k, v j = v k → HEq (P j) (P k)) ∧
      0 ≤ (∑ j, w j * ((v j).place.weight *
        ((P j).price.real L (i ∘ T) - H.real L (i ∘ T)))) + t * Price.arch T := by
  let s := Finset.univ.image v
  let f : I → s := fun j => ⟨v j, Finset.mem_image_of_mem v (Finset.mem_univ j)⟩
  obtain ⟨P, hp⟩ := h L hn hi s ht
  have cover : ∀ u : s, (∑ k, if f k = u then w k else 0) = 1 := by
    rintro ⟨u,hu⟩
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hu
    simpa only [f,Subtype.ext_iff] using hw j
  refine ⟨fun j => P (f j),fun j k e =>
    PrimeOrb.PlaceSum.coherent P (show f j = f k from Subtype.ext e),?_⟩
  let F : s → ℝ := fun u => u.val.place.weight *
    ((P u).price.real L (i ∘ T) - H.real L (i ∘ T))
  change 0 ≤ (∑ j, w j * F (f j)) + t * Price.arch T
  rw [PrimeOrb.PlaceSum.grouped f w cover F]
  exact hp

lemma ProductFormulaAt.query {H : ColdPrice A} {i : K →+* A}
    (h : H.ProductFormulaAt i) (L : Layout Plane X) {T : X → K}
    (hn : T ≠ 0) (hi : ∀ x, IsIntegral ℤ (T x)) {I : Type} [Fintype I]
    {v : I → FinPlace K} (hv : Function.Injective v) {t : ℝ} (ht : 0 < t) :
    ∃ P : ∀ j, Sample H i t (v j),
      0 ≤ (∑ j, (v j).place.weight * ((P j).price.real L (i ∘ T) - H.real L (i ∘ T))) +
        t * Price.arch T := by
  obtain ⟨P,_,hp⟩ := h.weighted L hn hi v (fun _ => 1) (by intro j; simp [hv.eq_iff]) ht
  exact ⟨P,by simpa only [one_mul] using hp⟩

lemma ProductFormulaAt.sample_nonempty {H : ColdPrice A} {i : K →+* A}
    (h : H.ProductFormulaAt i) {t : ℝ} (ht : 0 < t) (v : FinPlace K) :
    Nonempty (H.Sample i t v) := by
  have inj : Function.Injective (fun _ : Unit => v) := fun _ _ _ => Subsingleton.elim _ _
  obtain ⟨P,_⟩ := h.query (Layout.atom 0 Bool) (T := fun _ => 1)
    (fun e => one_ne_zero (congrFun e true)) (fun _ => isIntegral_one) inj ht
  exact ⟨P ()⟩

#print axioms PrimeOrb.PlaceSum.grouped
#print axioms ProductFormulaAt.weighted
#print axioms ProductFormulaAt.query
#print axioms ProductFormulaAt.sample_nonempty
end OAI.NumberTheory.ExtendedRiemannHypothesis.ColdPrice
