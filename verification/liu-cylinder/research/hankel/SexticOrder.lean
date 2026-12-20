import CubicSextic

/-!
The square hides two opposite signs. Cyclic changes of order preserve
the sign, and reversing an edge negates it. An edge is recoverable from
its square and this signed cubic reading.
-/
namespace FieldTarget.CylinderThesis.Differences
variable {K : Type*} [Field K]

def charge (t : K) := t^3 - 3*t

theorem oriented {a b c : K} (h : vieta a b c) :
    charge (a-b) = (a-b)*(b-c)*(c-a) := by
  unfold charge
  obtain ⟨he,hf,_⟩ := h
  linear_combination (a-b)*(a+b+c)*he - 3*(a-b)*hf

theorem three {a b c : K} (h : triple a b c) :
    charge (a-b) = charge (b-c) ∧ charge (b-c) = charge (c-a) ∧
    charge (a-b)^2 = -23 := by
  have hv := coeffs h
  have hh : charge (a-b)^2 = -23 := eq_neg_of_add_eq_zero_left (difference hv)
  refine ⟨?_,?_,hh⟩
  · rw [oriented hv,oriented (cycle hv)]; ring
  · rw [oriented (cycle hv),oriented (cycle (cycle hv))]; ring

theorem reverse (t : K) : charge (-t) = -charge t := by unfold charge; ring

theorem recover_charge {t : K} (h23 : (23:K) ≠ 0) (ht : sextic t = 0) :
    charge t / (t^2-3) = t := by
  have he : charge t = t*(t^2-3) := by unfold charge; ring
  have h : t^2 - 3 ≠ 0 := by
    intro ha
    change charge t ^ 2 + 23 = 0 at ht
    rw [he,ha,mul_zero,zero_pow (by decide : 2 ≠ 0),zero_add] at ht
    exact h23 ht
  rw [he,mul_div_cancel_right₀ _ h]

def orderEquiv (h2 : (2:K) ≠ 0) (h3 : (3:K) ≠ 0) (h23 : (23:K) ≠ 0) :
    {t : K // sextic t = 0} ≃ {z : K × K × K // triple z.1 z.2.1 z.2.2} where
  toFun t := ⟨(left t.val,right t.val,third t.val),roots h23 (reconstruct h2 h3 t.property).1⟩
  invFun z := ⟨z.val.1 - z.val.2.1,difference (coeffs z.property)⟩
  left_inv t := Subtype.ext (reconstruct h2 h3 t.property).2
  right_inv z := by
    obtain ⟨ha,hb,hc⟩ := recover h2 h3 z.property
    exact Subtype.ext (Prod.ext ha (Prod.ext hb hc))

#print axioms three
#print axioms reverse
#print axioms recover_charge
#print axioms orderEquiv
end FieldTarget.CylinderThesis.Differences
