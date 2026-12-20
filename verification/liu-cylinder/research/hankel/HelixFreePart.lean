import HelixVisibleFace

/-! Fix any set of coordinates. The remaining choices form an ordered factorization. -/
noncomputable section
namespace FieldTarget.CylinderThesis.Ellipse.Corners.Census
open Finset ArithmeticFunction
variable {N d m t : ℕ}



variable {q : ℕ}

def holding (S : Finset (Fin q)) (u : Fin q → ℕ) (m : ℕ) :=
  {v ∈ assignments q m | ∀ i ∈ S, v i = u i}

def freePart (S : Finset (Fin q)) (v : Fin q → ℕ) (i : Fin Sᶜ.card) : ℕ :=
  v (Sᶜ.equivFin.symm i).val

theorem freePart_eq (S : Finset (Fin q)) (v : Fin q → ℕ) (i : ↥(Sᶜ)) :
    freePart S v (Sᶜ.equivFin i) = v i.val := by
  simp [freePart]

theorem free_product (S : Finset (Fin q)) (u v : Fin q → ℕ)
    (h : ∀ i ∈ S, v i = u i) :
    (∏ i ∈ S, u i) * weight (freePart S v) = weight v := by
  have h1 : (∏ i ∈ S, u i) = ∏ i ∈ S, v i :=
    prod_congr rfl (fun i hi => (h i hi).symm)
  have h2 : weight (freePart S v) = ∏ i ∈ Sᶜ, v i := by
    change (∏ i, v (Sᶜ.equivFin.symm i).val) = _
    rw [Equiv.prod_comp Sᶜ.equivFin.symm (fun t => v t.val),prod_coe_sort]
  rw [h1,h2,prod_mul_prod_compl]
  rfl

theorem free_bij (S : Finset (Fin q)) (hm : 0 < m) {u : Fin q → ℕ}
    (hu : u ∈ assignments q m) :
    Set.BijOn (freePart S) (holding S u m) (assignments Sᶜ.card (m / ∏ i ∈ S, u i)) := by
  have hu' := (free_product S u u (by simp)).trans hu
  have hp : 0 < ∏ i ∈ S, u i := Nat.pos_of_ne_zero (by
    intro h
    rw [h,zero_mul] at hu'
    omega)
  constructor
  · rintro v ⟨hv,he⟩
    have hw := (free_product S u v he).trans hv
    change weight (freePart S v) = m / _
    rw [← hw,Nat.mul_div_cancel_left _ hp]
  constructor
  · rintro v ⟨_,hv⟩ w ⟨_,hw⟩ he
    funext i
    by_cases hi : i ∈ S
    · exact (hv i hi).trans (hw i hi).symm
    · let a : ↥(Sᶜ) := ⟨i, mem_compl.mpr hi⟩
      exact (freePart_eq S v a).symm.trans ((congrFun he _).trans (freePart_eq S w a))
  · intro w hw
    let v : Fin q → ℕ := fun i => if h : i ∈ Sᶜ then w (Sᶜ.equivFin ⟨i,h⟩) else u i
    have hv : ∀ i ∈ S, v i = u i := by
      intro i hi
      simp [v,hi]
    have h : freePart S v = w := by
      funext i
      simp only [freePart,v,dite_eq_left (Sᶜ.equivFin.symm i).property]
      simp
    refine ⟨v,⟨?_,hv⟩,h⟩
    change weight w = m / _ at hw
    change weight v = m
    rw [← free_product S u v hv,h,hw,Nat.mul_div_cancel' (show (∏ i ∈ S, u i) ∣ m from
      ⟨_,hu'.symm⟩)]

#print axioms free_product
#print axioms free_bij
end FieldTarget.CylinderThesis.Ellipse.Corners.Census
