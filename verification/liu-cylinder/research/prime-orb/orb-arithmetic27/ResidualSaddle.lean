import ResidualWeighted
import Mathlib.Topology.Sion

/-! ## The saddle point for the finite covering problem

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

variable {S : Type} [Fintype S]

lemma convex (S : Type) [Fintype S] : Convex ℝ (laws S) := by
  intro x hx y hy a b ha hb hab
  refine ⟨fun s => add_nonneg (mul_nonneg ha (hx.1 s)) (mul_nonneg hb (hy.1 s)),?_⟩
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_add_distrib,
    ←Finset.mul_sum,hx.2,hy.2,mul_one,hab]

lemma compact (S : Type) [Fintype S] : IsCompact (laws S) := by
  have cl : IsClosed (laws S) := by
    have eq : laws S = (⋂ s : S, {w : S → ℝ | 0 ≤ w s}) ∩
        {w : S → ℝ | ∑ s, w s = 1} := by ext; simp [laws]
    rw [eq]
    exact (isClosed_iInter fun s => isClosed_le continuous_const (continuous_apply s)).inter
      (isClosed_eq (continuous_finsetSum _ fun s _ => continuous_apply s) continuous_const)
  refine (isCompact_Icc (a:=(0 : S → ℝ)) (b:=1)).of_isClosed_subset cl ?_
  exact fun _ h => ⟨h.1,one h⟩

def point (s : S) (t : S) : ℝ := if s = t then 1 else 0
lemma point_mem (s : S) : point s ∈ laws S :=
  ⟨fun t => by unfold point; split <;> norm_num,by simp [point]⟩

lemma inhabited_laws (S : Type) [Fintype S] [Nonempty S] : (laws S).Nonempty :=
  ⟨_,point_mem (Classical.ofNonempty)⟩

variable [Fintype E] (P : E → Set S)

def score (w : S → ℝ) (p : E → ℝ) : ℝ :=
  ∑ e, p e * mass (P e) w

lemma convex_score (p : E → ℝ) : ConvexOn ℝ (laws S) (fun w => score P w p) := by
  refine ⟨convex _,?_⟩
  intro x hx y hy a b ha hb hab
  apply le_of_eq
  simp only [score,mass,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_add_distrib,
    ← Finset.mul_sum,mul_add]
  rw [Finset.mul_sum,Finset.mul_sum]
  exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun _ _ => by ring)
    (Finset.sum_congr rfl fun _ _ => by ring)

lemma concave_score (w : S → ℝ) : ConcaveOn ℝ (laws E) (score P w) := by
  refine ⟨convex _,?_⟩
  intro x hx y hy a b ha hb hab
  apply le_of_eq
  simp only [score,Pi.add_apply,Pi.smul_apply,smul_eq_mul,add_mul,
    Finset.sum_add_distrib,Finset.mul_sum,mul_assoc]

lemma saddle [Nonempty S] [Nonempty E] :
    ∃ w ∈ laws S, ∃ p ∈ laws E, IsSaddlePointOn (laws S) (laws E) (score P) w p := by
  refine Sion.exists_isSaddlePointOn (inhabited_laws _) (convex _) (compact _) ?_
    (fun p _ => (convex_score P p).quasiconvexOn) (convex _) (inhabited_laws _)
    (compact _) ?_ (fun w _ => (concave_score P w).quasiconcaveOn)
  · intro p _
    apply ContinuousOn.lowerSemicontinuousOn
    unfold score mass
    fun_prop
  · intro w _
    apply ContinuousOn.upperSemicontinuousOn
    unfold score
    fun_prop

#print axioms compact
#print axioms convex_score
#print axioms concave_score
#print axioms saddle
end OrbArithmetic.Residual
