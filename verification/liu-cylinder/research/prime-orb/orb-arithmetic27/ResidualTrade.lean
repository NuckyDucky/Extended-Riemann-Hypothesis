import ResidualJoint

/-! ## A worst-case trade between extra price and supplemental messages

Uses the OpenAI math plane and price API, revision
0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.
-/
noncomputable section
namespace OrbArithmetic.Residual
open Filter Real NumberField FieldTarget MeasureTheory
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.ExtendedRiemannHypothesis
open Primes Activation Activation.Extraction
open OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror (reflY reflY_zero reflY_one reflY_symm reflY_reflY reflY_eq)
open scoped Classical RealInnerProductSpace Topology
set_option linter.concreteInstances false
set_option maxRecDepth 5000
set_option maxHeartbeats 950000

variable {K : Type} [Field K] [NumberField K] {Q : DigitPrime K} {sa : ScaleParams}
  {s : Scale Q.q sa} {E ι X : Type} {n C : ℕ} {V : View Plane E}
  {a : ι → Low Q E} {y : Fin n → E → 𝓞 K}

variable {F κ : Type} {W : View Plane F} {b : κ → Low Q F} {z : Fin n → F → 𝓞 K}

open OrbArithmetic.Channel
variable {T Y : Type} {G : ColdPrice K} {J : ColdPrice (ZMod Q.q)}

variable {S : Type} [Fintype S] [Fintype E] {P : E → Set S}
  {D : ℝ} {g : E → Y} {z : E → S}

omit [Fintype S] in
/-- The distribution passes to any surjective relabeling of the answers. -/
theorem Fractional.push (h : Fractional (block g z) D) (hd : 0 ≤ D)
    [Fintype T] {f : S → T} (onto : Function.Surjective f) :
    Fractional (block g (f ∘ z)) D := by
  obtain ⟨p,hp,all⟩ := h
  refine ⟨p,hp,fun t => ?_⟩
  obtain ⟨s,rfl⟩ := onto t
  refine (all s).trans (mul_le_mul_of_nonneg_left ?_ hd)
  apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun e _ _ => hp.1 e)
  intro e he
  obtain ⟨u,hu,rfl⟩ := (Finset.mem_filter.mp he).2
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,u,hu,rfl⟩

theorem Fractional.part [Nonempty E] (h : Fractional P D) (hd : 0 ≤ D) (A : Set S) :
    ∃ e : E, (Nat.card A:ℝ) ≤ D * Nat.card (A ∩ P e : Set S) := by
  obtain ⟨p,hp,all⟩ := h.expected
  obtain ⟨e,_,he⟩ := Finset.univ.exists_max_image (fun e => Nat.card (A ∩ P e : Set S))
    Finset.univ_nonempty
  refine ⟨e,(all A).trans (mul_le_mul_of_nonneg_left ?_ hd)⟩
  calc
    _ ≤ ∑ u, p u * Nat.card (A ∩ P e : Set S) :=
        Finset.sum_le_sum fun u hu => mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (he u hu)) (hp.1 u)
    _ = _ := by rw [← Finset.sum_mul,hp.2,one_mul]

omit [Fintype S] in
/-- A decoder can use the entire key. On a fixed first answer, distinct
correct completions in a single class need distinct supplemental messages. -/
theorem local_count (g : E → Y) (z : E → S) (A : Set S) (c : E → X)
    (ok : ∀ u v, z u ∈ A → z v ∈ A → g u = g v → c u = c v → z u = z v) (e : E) :
    Nat.card (A ∩ block g z e : Set S) ≤ Nat.card (Set.range c) := by
  let D := A ∩ block g z e
  choose rep hr hz using fun x : D => x.property.2
  refine Nat.card_le_card_of_injective
    (fun x : D => (⟨c (rep x),rep x,rfl⟩ : Set.range c)) ?_
  intro x y h
  refine Subtype.ext ((hz x).symm.trans ((ok _ _ ?_ ?_
    ((hr x).trans (hr y).symm) (congrArg Subtype.val h)).trans (hz y)))
  · rw [hz];exact x.property.1
  · rw [hz];exact y.property.1

theorem Fractional.transcript [Nonempty E] (h : Fractional (block g z) D)
    (hd : 0 ≤ D) (A : Set S) (c : E → X)
    (ok : ∀ u v, z u ∈ A → z v ∈ A → g u = g v → c u = c v → z u = z v) :
    (Nat.card A:ℝ) ≤ D * Nat.card (Set.range c) := by
  obtain ⟨e,he⟩ := h.part hd A
  exact he.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (local_count g z A c ok e)) hd)

#print axioms Fractional.push
#print axioms Fractional.part
#print axioms local_count
#print axioms Fractional.transcript
end OrbArithmetic.Residual
