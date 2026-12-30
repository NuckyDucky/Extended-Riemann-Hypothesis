import ResidualLift

/-! ## The same test law bounds every classwise reward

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

variable {S : Type} [Fintype E] [Fintype S] {D M : ℝ} {g : E → Y} {z : E → S}
  {q : Lift g z D} {A : Set S}

def total (q : Lift g z D) (A : Set S) (w : E → ℝ) : ℝ :=
  ∑ s ∈ Finset.univ.filter (· ∈ A), ∑ e, q.weight s e * w (q.rep s e)

theorem column (q : Lift g z D) (A : Set S) (w : E → ℝ)
    (hw : ∀ u, 0 ≤ w u) (e : E) :
    (∑ s ∈ Finset.univ.filter (· ∈ A), q.weight s e * w (q.rep s e)) ≤
    D * q.p e * ∑ s ∈ Finset.univ.filter (· ∈ A ∩ block g z e), w (q.rep s e) := by
  simp only [Set.mem_inter_iff]
  conv_rhs => rw [← Finset.filter_filter,Finset.mul_sum,Finset.sum_filter]
  refine Finset.sum_le_sum fun s _ => ?_
  by_cases hs : s ∈ block g z e
  · rw [ite_eq_left hs]
    exact mul_le_mul_of_nonneg_right (q.upper _ _) (hw _)
  · rw [ite_eq_right hs,q.outside s e hs,zero_mul]

theorem total_le (q : Lift g z D) (hd : 0 ≤ D) (A : Set S) (w : E → ℝ)
    (hw : ∀ u, 0 ≤ w u) (m : E → ℝ)
    (bound : ∀ e, (∑ s ∈ Finset.univ.filter (· ∈ A ∩ block g z e), w (q.rep s e)) ≤ m e) :
    total q A w ≤ D * ∑ e, q.p e * m e := by
  unfold total
  rw [Finset.sum_comm,Finset.mul_sum]
  refine Finset.sum_le_sum fun e _ => ?_
  rw [← mul_assoc]
  exact (column q A w hw e).trans
    (mul_le_mul_of_nonneg_left (bound e) (mul_nonneg hd (q.law.1 e)))

theorem total_uniform (q : Lift g z D) (hd : 0 ≤ D) (A : Set S) (w : E → ℝ)
    (hw : ∀ u, 0 ≤ w u)
    (bound : ∀ e, (∑ s ∈ Finset.univ.filter (· ∈ A ∩ block g z e), w (q.rep s e)) ≤ M) :
    total q A w ≤ D * M := by
  have b := total_le q hd A w hw (fun _ => M) bound
  rwa [← Finset.sum_mul,q.law.2,one_mul] at b

theorem total_lower (q : Lift g z D) (A : Set S) (w : E → ℝ) (f : S → ℝ)
    (hw : ∀ u, z u ∈ A → f (z u) ≤ w u) :
    (∑ s ∈ Finset.univ.filter (· ∈ A), f s) ≤ total q A w := by
  apply Finset.sum_le_sum
  intro s hs
  calc
    f s = ∑ e, q.weight s e * f s := by rw [← Finset.sum_mul,(q.prob s).2,one_mul]
    _ ≤ _ := by
      refine Finset.sum_le_sum fun e _ => ?_
      rcases (q.prob s).1 e |>.eq_or_lt with h|h
      · rw [← h,zero_mul,zero_mul]
      have eq := (q.valid h).2
      apply mul_le_mul_of_nonneg_left _ h.le
      simpa only [eq] using hw (q.rep s e) (eq.symm ▸ (Finset.mem_filter.mp hs).2)

#print axioms column
#print axioms total_le
#print axioms total_uniform
#print axioms total_lower
end OrbArithmetic.Residual
