import ResidualCoins

/-! ## Counting correct completions under a common finite random seed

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

variable {S : Type} {g : E → Y} {z : E → S} {M H : ℕ} {α : ℝ}

def Chance (g : E → Y) (z : E → S) (M : ℕ) (α : ℝ) : Prop :=
  ∃ (R : Type) (_ : Fintype R) (p : R → ℝ) (c : R → E → Fin M) (ok : R → Set E),
    p ∈ laws R ∧
    (∀ r u v, u ∈ ok r → v ∈ ok r → g u = g v → c r u = c r v → z u = z v) ∧
    ∀ u, α ≤ average p (win ∘ ok) u

/-- Count correct labels, choosing just one state for each distinct label. -/
theorem Chance.on_set (h : Chance g z M α) {D : Type} [Fintype D] (v : D → E)
    (same : ∀ x y, g (v x) = g (v y)) (inj : Function.Injective (z ∘ v)) :
    α * Fintype.card D ≤ M := by
  obtain ⟨R,_,p,c,ok,hp,read,all⟩ := h
  have cr (r : R) : (∑ x, win (ok r) (v x)) ≤ (M:ℝ) := by
    let L := {x : D // v x ∈ ok r}
    have hi : Function.Injective (fun x : L => c r (v x)) := by
      intro x y eq
      exact Subtype.ext (inj (read r _ _ x.property y.property (same ..) eq))
    have b := Fintype.card_le_of_injective _ hi
    rw [Fintype.card_fin] at b
    unfold win
    rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
    exact Nat.cast_le.mpr (by simpa only [L,Fintype.card_subtype] using b)
  calc
    _ = ∑ _ : D, α := by simp [mul_comm]
    _ ≤ ∑ x, average p (win ∘ ok) (v x) := Finset.sum_le_sum fun x _ => all _
    _ ≤ ∑ r, p r * M := by
      unfold average
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun r _ => ?_
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (cr r) (hp.1 r)
    _ = _ := by rw [← Finset.sum_mul,hp.2,one_mul]

theorem Chance.count [Finite E] (h : Chance g z M α) (b : Y) :
    α * Nat.card (fibre g z b) ≤ M := by
  let := (finite g z b).fintype
  choose v hv hz using fun s : fibre g z b => s.property
  rw [Nat.card_eq_fintype_card]
  refine h.on_set v (fun x y => (hv x).trans (hv y).symm) ?_
  intro x y e
  exact Subtype.ext ((hz x).symm.trans (e.trans (hz y)))

#print axioms Chance.on_set
#print axioms Chance.count
end OrbArithmetic.Residual
