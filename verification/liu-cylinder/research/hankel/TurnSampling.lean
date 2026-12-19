import TurnCells

/-!
An upper bound on separated choices controls the whole overlapping
family. No absolute values on pair coefficients enter the argument.
-/
noncomputable section
namespace FieldTarget.CylinderThesis.TurnCells
open Finset

variable {ι γ α : Type*} [Fintype ι] [Fintype γ] [DecidableEq γ]
  [Fintype α] [DecidableEq α]

def picked (u v : ι → γ) (k : ι → α) (x : γ → Option α) (i : ι) : ℝ :=
  mark (u i) (v i) (k i) x

def form (w : ι → ι → ℝ) (f : ι → ℝ) : ℝ :=
  ∑ i, ∑ j, w i j * (f i * f j)

def cost (e f : ι → ℝ) : ℝ := ∑ i, e i * f i

omit [Fintype ι] [Fintype γ] [DecidableEq γ] [Fintype α] in
theorem separated {u v : ι → γ} {k : ι → α} (x : γ → Option α)
    {i j : ι} (hi : picked u v k x i ≠ 0) (hj : picked u v k x j ≠ 0) :
    u i ≠ v j ∧ v i ≠ u j ∧ (u i = u j → k i = k j) := by
  simp [picked,mark] at hi hj
  refine ⟨fun h => ?_,fun h => ?_,fun h => ?_⟩
  · have : some (k i) = none := hi.1.symm.trans ((congrArg x h).trans hj.2)
    contradiction
  · have : none = some (k j) := hi.2.symm.trans ((congrArg x h).trans hj.1)
    contradiction
  · exact Option.some.inj (hi.1.symm.trans ((congrArg x h).trans hj.1))

theorem upper {p : α → ℝ} (hp : ∑ j, p j = 1) (hn : ∀ j, 0 ≤ p j)
    (u v : ι → γ) (k : ι → α) (hu : ∀ i, u i ≠ v i)
    (w : ι → ι → ℝ) (e : ι → ℝ) (D : ℝ)
    (hfar : ∀ i j, w i j ≠ 0 →
      u i ≠ u j ∧ u i ≠ v j ∧ v i ≠ u j ∧ v i ≠ v j)
    (h : ∀ x, form w (picked u v k x) ≤ D * cost e (picked u v k x)) :
    form w (fun i => p (k i)) ≤ 4*D*cost e (fun i => p (k i)) := by
  have a : (∑ x, law p x * form w (picked u v k x)) =
      form w (fun i => p (k i)) / 16 := by
    unfold form
    simp only [mul_sum]
    rw [sum_comm, sum_div]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_comm, sum_div]
    refine sum_congr rfl fun j _ => ?_
    by_cases hz : w i j = 0
    · simp [hz]
    obtain ⟨a,b,c,d⟩ := hfar i j hz
    simp only [picked, mul_left_comm (law p _) (w i j), ← mul_sum]
    rw [independent hp _ _ _ _ _ _ (hu i) (hu j) a b c d]
    ring
  have b : (∑ x, law p x * cost e (picked u v k x)) =
      cost e (fun i => p (k i)) / 4 := by
    unfold cost
    simp only [mul_sum]
    rw [sum_comm, sum_div]
    refine sum_congr rfl fun i _ => ?_
    simp only [picked,mul_left_comm (law p _) (e i), ← mul_sum]
    rw [marginal hp _ _ _ (hu i)]
    ring
  have h₀ := sum_le_sum (s:=univ) (fun x _ => mul_le_mul_of_nonneg_left (h x) (law_nonneg hn x))
  simp only [mul_left_comm (law p _) D] at h₀
  rw [a,← mul_sum,b] at h₀
  linarith

#print axioms separated
#print axioms upper

end FieldTarget.CylinderThesis.TurnCells
