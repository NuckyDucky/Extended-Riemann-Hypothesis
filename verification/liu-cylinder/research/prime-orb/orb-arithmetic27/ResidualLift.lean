import ResidualTrade

/-! ## A distribution of actual realizations for each requested label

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

variable {S : Type} [Fintype E] {D : ℝ} {g : E → Y} {z : E → S}

/-- Choose a representative realization for each possible label in each class.
An absent label receives zero weight. -/
structure Lift (g : E → Y) (z : E → S) (D : ℝ) where
  p : E → ℝ
  law : p ∈ laws E
  rep : S → E → E
  match_on : ∀ s e, s ∈ block g z e → g (rep s e) = g e ∧ z (rep s e) = s
  weight : S → E → ℝ
  prob : ∀ s, weight s ∈ laws E
  outside : ∀ s e, s ∉ block g z e → weight s e = 0
  upper : ∀ s e, weight s e ≤ D * p e

theorem Lift.valid (q : Lift g z D) {s : S} {e : E} (h : 0 < q.weight s e) :
    g (q.rep s e) = g e ∧ z (q.rep s e) = s :=
  q.match_on s e (by by_contra hs; exact h.ne' (q.outside _ _ hs))

theorem Fractional.lift (h : Fractional (block g z) D) (hd : 0 ≤ D) :
    Nonempty (Lift g z D) := by
  obtain ⟨p,hp,all⟩ := h
  have reps (s : S) (e : E) :
      ∃ u : E, s ∈ block g z e → g u = g e ∧ z u = s := by
    by_cases hs : s ∈ block g z e
    · obtain ⟨u,hu,he⟩ := hs
      exact ⟨u,fun _ => ⟨hu,he⟩⟩
    exact ⟨e,fun hh => (hs hh).elim⟩
  choose rep hrep using reps
  let m (s : S) := mass {e | s ∈ block g z e} p
  have pos (s : S) : 0 < m s := by
    by_contra! hh
    exact (not_le_of_gt (show (0:ℝ) < 1 by norm_num))
      ((all s).trans (mul_nonpos_of_nonneg_of_nonpos hd hh))
  let w (s : S) (e : E) := if s ∈ block g z e then p e / m s else 0
  refine ⟨p,hp,rep,hrep,w,fun s => ⟨fun e => ?_,?_⟩,fun s e he => ?_,fun s e => ?_⟩
  · unfold w
    split
    · exact div_nonneg (hp.1 e) (pos s).le
    · exact le_rfl
  · change (∑ e, if s ∈ block g z e then p e / m s else 0) = 1
    rw [← Finset.sum_filter,← Finset.sum_div]
    exact div_self (pos s).ne'
  · exact ite_eq_right he
  · unfold w
    split
    · rw [div_le_iff₀ (pos s),mul_right_comm]
      exact le_mul_of_one_le_left (hp.1 e) (all s)
    · exact mul_nonneg hd (hp.1 e)

#print axioms Lift.valid
#print axioms Fractional.lift
end OrbArithmetic.Residual
