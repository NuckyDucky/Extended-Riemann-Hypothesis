import HelixUnlabelled

/-! Two points per axis extend a fixed phase to all offsets. -/
noncomputable section
namespace FieldTarget.CylinderThesis.Ellipse.Corners.Census
open Finset ArithmeticFunction
variable {N d m t : ℕ}


/-- Extend equality from one residue class per axis to every point.
The hypothesis states precisely the two-point test on each line. -/
theorem extend_phase {α : Type*} {f g : (Fin d → ℕ) → α}
    (line : ∀ x i a b, f (Function.update x i a) = g (Function.update x i a) →
      f (Function.update x i b) = g (Function.update x i b) → a = b ∨ f x = g x)
    (e : Fin d → ℕ) (hz : ∀ z, f (e + turns z) = g (e + turns z)) : f = g := by
  have step (T : Finset (Fin d)) (x : Fin d → ℕ)
      (hx : ∀ i, i ∉ T → ∃ n, x i = e i + 3*n) : f x = g x := by
    induction T using Finset.induction_on generalizing x with
    | empty =>
      choose z h using fun i => hx i (notMem_empty i)
      rw [show x = e + turns z from funext h]
      exact hz z
    | @insert i T _ ih =>
      have h (n : ℕ) :
          f (Function.update x i (e i + 3*n)) = g (Function.update x i (e i + 3*n)) := by
        apply ih
        intro j hj
        by_cases hji : j = i
        · subst j
          exact ⟨n,Function.update_self _ _ _⟩
        rw [Function.update_of_ne hji]
        exact hx j (by simp [hji,hj])
      exact (line x i _ _ (h 0) (h 1)).resolve_left (by omega)
  exact funext fun x => step univ x (by simp)

def level (a : ℤ) (x : Fin d → ℕ) (u : ℤ) (j : Fin d → ℕ) :=
  a * (weight (x + j) : ℤ) + u

theorem level_affine (a : ℤ) (x : Fin d → ℕ) (u : ℤ) (j : Fin d → ℕ) (i : Fin d) :
    ∃ c h : ℤ, ∀ n : ℕ, level a x u (Function.update j i n) = c*n+h := by
  let p := ∏ t ∈ univ.erase i, (x t+j t)
  refine ⟨a*p,a*x i*p+u,fun n => ?_⟩
  have key : weight (x + Function.update j i n) = (x i+n)*p := by
    unfold weight
    rw [← mul_prod_erase _ _ (mem_univ i)]
    simp only [Pi.add_apply,Function.update_self]
    congr 1
    exact prod_congr rfl fun t ht => by simp [(mem_erase.mp ht).1]
  rw [level,key]
  push_cast
  ring

theorem level_two (a b : ℤ) (x y : Fin d → ℕ) (u v : ℤ)
    (j : Fin d → ℕ) (i : Fin d) (r s : ℕ)
    (hr : level a x u (Function.update j i r) = level b y v (Function.update j i r))
    (hs : level a x u (Function.update j i s) = level b y v (Function.update j i s)) :
    r = s ∨ level a x u j = level b y v j := by
  obtain ⟨p,q,h⟩ := level_affine a x u j i
  obtain ⟨w,t,k⟩ := level_affine b y v j i
  rw [h,k] at hr hs
  have he := affine_two hr hs (j i)
  rw [← h,← k,Function.update_eq_self] at he
  exact he

#print axioms extend_phase
#print axioms level_affine
#print axioms level_two
end FieldTarget.CylinderThesis.Ellipse.Corners.Census
