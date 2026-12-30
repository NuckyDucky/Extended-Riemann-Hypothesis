import ResidualSaddle

/-! ## One covering distribution works for every answer simultaneously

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
  {D : ℝ}

lemma point_left (s : S) (p : E → ℝ) :
    score P (point s) p = mass {e | s ∈ P e} p := by
  change ∑ e, p e * (∑ t ∈ Finset.univ.filter (· ∈ P e), point s t) =
    ∑ e ∈ Finset.univ.filter (fun e => s ∈ P e), p e
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro e _
  simp [point,Finset.sum_ite_eq,mul_ite]

lemma point_right (e : E) (w : S → ℝ) :
    score P w (point e) = mass (P e) w := by
  simp [score,point,ite_mul]

/-- One probability distribution on states covers *every* answer at once.
The distribution does not depend on the desired subset or answer. -/
def Fractional (P : E → Set S) (D : ℝ) : Prop :=
  ∃ p ∈ laws E, ∀ s, 1 ≤ D * mass {e | s ∈ P e} p

theorem Heavy.simultaneous [Nonempty S] [Nonempty E] (h : Heavy P D) (hd : 0 ≤ D) :
    Fractional P D := by
  obtain ⟨w,hw,p,hp,hp'⟩ := saddle P
  obtain ⟨e,he⟩ := h w hw
  refine ⟨p,hp,fun s => he.trans (mul_le_mul_of_nonneg_left ?_ hd)⟩
  have hs := hp' _ (point_mem s) _ (point_mem e)
  rwa [point_left,point_right] at hs

lemma score_sum (p : E → ℝ) (A : Set S) :
    (∑ s ∈ Finset.univ.filter (· ∈ A), score P (point s) p) =
      ∑ e, p e * Nat.card (A ∩ P e : Set S) := by
  unfold score
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [← Finset.mul_sum]
  apply congrArg (p e * ·)
  have ind (s : S) : mass (P e) (point s) = if s ∈ P e then 1 else 0 := by
    simp [point,mass,Finset.sum_ite_eq]
  simp_rw [ind]
  rw [← Finset.sum_filter, Finset.filter_filter]
  simp only [Nat.card_eq_fintype_card,Fintype.card_subtype,
    Finset.sum_const,nsmul_eq_mul,mul_one,Set.mem_inter_iff]

theorem Fractional.expected (h : Fractional P D) :
    ∃ p ∈ laws E, ∀ A : Set S, (Nat.card A:ℝ) ≤
      D * ∑ e, p e * Nat.card (A ∩ P e : Set S) := by
  obtain ⟨p,hp,all⟩ := h
  refine ⟨p,hp,fun A => ?_⟩
  rw [← score_sum,Finset.mul_sum]
  have h' := Finset.sum_le_sum (s:=Finset.univ.filter (· ∈ A)) (fun s _ => all s)
  simpa only [point_left,Nat.card_eq_fintype_card,Fintype.card_subtype,
    Finset.sum_const,nsmul_eq_mul,mul_one] using h'

#print axioms point_left
#print axioms point_right
#print axioms Heavy.simultaneous
#print axioms Fractional.expected
end OrbArithmetic.Residual
