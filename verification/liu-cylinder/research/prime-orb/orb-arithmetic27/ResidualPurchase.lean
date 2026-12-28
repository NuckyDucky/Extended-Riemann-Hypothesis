import ResidualPlan
import ResidualExtension

/-! ## A paid refinement achieves the integer upper price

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

variable {S I : Type} {M j k : ℕ} {u : S → I} {f : S → T}

variable [Fintype I] [Fintype S] [Nonempty S] [Finite E] [Nonempty E]
    [Fintype ι] {A : Type} [Field A] {H : ColdPrice A} {i : K →+* A}
    {x t : ℝ} {U : View Plane E} {z : E → S}

omit [Fintype I] [Fintype S] [Nonempty S] [Nonempty E] in
theorem Plan.held (h : Plan z (key U) u f M) :
    U.center.Holds finalSite (u ∘ z) :=
  (holds_iff _).mpr h.kept

lemma width_pos (u : S → I) (f : S → T) (hm : 0 < M) : 0 < width u f M := by
  obtain ⟨g,_⟩ := coding u f hm
  exact Nat.zero_le _ |>.trans_lt (g (Classical.ofNonempty)).isLt

def bill (n M : ℕ) := log M / n / 100

theorem purchase (hn : 0 < n) (hm : 0 < M) (red : IsReduction (H.global i) Q.res J)
    (low : LowOK V n a x t) (z : E → S) (u : S → I) (f : S → T) :
    ∃ U : View Plane E, Extension (H.restrict i) J V a n (bill n (width u f M)) U ∧
      Nonempty (Plan z (key U) u f M) := by
  obtain ⟨g,⟨h⟩⟩ := coding u f hm
  have : NeZero (width u f M) := ⟨(width_pos u f hm).ne'⟩
  let c := g ∘ z
  have b := ceiling red low (id : Fin (width u f M) → Fin (width u f M)) c
  rw [price,Set.range_id,Nat.card_univ,Nat.card_fin,Function.id_comp] at b
  refine ⟨_,read c b hn,⟨h.send ∘ z,?_,?_⟩⟩
  · exact fun x y eq => h.kept _ _ (agree eq c (augment _ c))
  · exact fun x y eq => h.finish _ _ (agree eq c (augment _ c))

#print axioms Plan.held
#print axioms width_pos
#print axioms purchase
end OrbArithmetic.Residual
