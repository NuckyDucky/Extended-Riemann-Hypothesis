module
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.ProductFormula
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Tangent
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Basic
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Soft
import OAI.NumberTheory.Transcendence.Arith.Place.Value

/-! ## How much of a product formula does a reduction use?

One thermal sample at the prescribed ideal, with any positive
temperature, suffices. There is a converse for the intermediate
inequality at that sample, using only constant tensors. This converse
is not asserted for the final inequality at the cold ambient price.

The last compatibility signature and the place/price APIs use
OpenAI math 0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.
-/
@[expose] public section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.ColdPrice
open NumberField OAI.NumberTheory.Transcendence Arith Tensor

variable {A K F : Type} [Field A] [Field K] [NumberField K] [Field F]
  {H : ColdPrice A} {i : K →+* A} {t : ℝ} {v : FinPlace K}
  {ρ : 𝓞 K →+* F}

namespace AtPlace

def atKernel (ρ : 𝓞 K →+* F) (hρ : Function.Surjective ρ) : FinPlace K := by
  have mx := RingHom.ker_isMaximal_of_surjective ρ hρ
  exact ⟨RingHom.ker ρ,mx.isPrime,
    Ring.ne_bot_of_isMaximal_of_not_isField mx (RingOfIntegers.not_isField K)⟩

/-- Only a singleton integral query is used for existence. -/
theorem one (pf : H.ProductFormulaAt i) (ht : 0 < t) (v : FinPlace K) :
    Nonempty (H.Sample i t v) := by
  classical
  obtain ⟨p,_⟩ := pf (Layout.atom 0 Unit) (T:=fun _ => 1)
    (fun h => one_ne_zero (congrFun h ())) (fun _ => isIntegral_one) {v} ht
  exact ⟨p ⟨v,by simp⟩⟩

theorem unit_bound (p : H.Sample i t v) (ht : 0 < t) (x : 𝓞 K) :
    p.av (i x) ≤ 1 := by
  rw [p.av_map]
  exact Real.rpow_le_one (v.abv.nonneg _) (v.abv_le_one x) ht.le

theorem test (p : H.Sample i t v) (ht : 0 < t) (x : 𝓞 K) :
    p.av (i x) < 1 ↔ x ∈ v.asIdeal := by
  rw [p.av_map,← v.abv_lt_one_iff]
  refine ⟨fun h => lt_of_not_ge fun h' => ?_,fun h =>
    Real.rpow_lt_one (v.abv.nonneg _) h ht⟩
  exact (not_le.mpr h) (Real.one_le_rpow h' ht.le)

/-- One common residue price between the two levels, even for an empty
layout or a zero tensor. All finite tests follow the price choice. -/
def Through (p : H.Sample i t v) (ρ : 𝓞 K →+* F) (J : ColdPrice F) : Prop :=
  ∀ {X : Type} [Finite X] (L : Layout Plane X) (T : X → 𝓞 K),
    J.val L (ρ ∘ T) ≤ p.price.val L (fun x => i (T x)) ∧
    p.price.val L (fun x => i (T x)) ≤ H.val L (fun x => i (T x))

theorem supply (p : H.Sample i t v) (ht : 0 < t) (hρ : Function.Surjective ρ)
    (hv : v.asIdeal = RingHom.ker ρ) : ∃ J, Through p ρ J := by
  let j := i.comp (algebraMap (𝓞 K) K)
  have ok (x : 𝓞 K) : p.av (j x) < 1 ↔ ρ x = 0 := by
    change p.av (i (x:K)) < 1 ↔ _
    rw [test p ht x,hv,RingHom.mem_ker]
  obtain ⟨J,hJ⟩ := p.price.exists_residue j ρ hρ (unit_bound p ht) ok
  exact ⟨J,fun L T => ⟨hJ L T,p.upper L (fun x => unit_bound p ht (T x))⟩⟩

theorem necessary (p : H.Sample i t v) (ht : 0 < t)
    {J : ColdPrice F} (h : Through p ρ J) : v.asIdeal = RingHom.ker ρ := by
  have mx : v.asIdeal.IsMaximal := inferInstance
  refine mx.eq_of_le (RingHom.ker_ne_top ρ) ?_
  intro x hx
  rw [RingHom.mem_ker]
  by_contra ne
  have top := (h (Layout.atom 0 Unit) (fun _ => x)).1
  change J.val _ (fun _ : Unit => ρ x) ≤ p.price.val _ (fun _ : Unit => i (x:K)) at top
  rw [J.val_const,p.price.val_const,trivAV_eq_one ne,
    logBot_le_logBot zero_le_one (p.av.nonneg _)] at top
  exact (not_le.mpr ((test p ht x).mpr hx)) top

theorem through_iff (p : H.Sample i t v) (ht : 0 < t) (hρ : Function.Surjective ρ) :
    (∃ J, Through p ρ J) ↔ v.asIdeal = RingHom.ker ρ :=
  ⟨fun ⟨_,h⟩ => necessary p ht h,supply p ht hρ⟩

theorem at_zero : ¬ Nonempty (H.Sample i 0 v) := by
  rintro ⟨p⟩
  have h := p.av_map 0
  rw [map_zero,map_zero,Real.rpow_zero] at h
  exact zero_ne_one h

theorem reduction_at (pf : H.ProductFormulaAt i) (ht : 0 < t) (hρ : Function.Surjective ρ) :
    ∃ (p : H.Sample i t (atKernel ρ hρ)) (J : ColdPrice F), Through p ρ J := by
  obtain ⟨p⟩ := one pf ht (atKernel ρ hρ)
  exact ⟨p,supply p ht hρ rfl⟩

#print axioms one
#print axioms test
#print axioms through_iff
#print axioms at_zero
#print axioms reduction_at
end AtPlace

theorem ProductFormulaAt.exists_reduction {H : ColdPrice A} {i : K →+* A} (h : H.ProductFormulaAt i)
    (ρ : 𝓞 K →+* F) (hρ : Function.Surjective ρ) :
    ∃ J : ColdPrice F, ∀ {X : Type} [Finite X] (L : Layout Plane X) (T : X → 𝓞 K),
      J.val L (ρ ∘ T) ≤ H.val L (fun x => i (T x)) := by
  obtain ⟨_,J,both⟩ := AtPlace.reduction_at h zero_lt_one hρ
  exact ⟨J,fun L T => (both L T).1.trans (both L T).2⟩

#print axioms ProductFormulaAt.exists_reduction
end OAI.NumberTheory.ExtendedRiemannHypothesis.ColdPrice
