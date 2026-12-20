import HelixMargin

/-! The two signs of a visible grid expose two more ordered factors. -/
noncomputable section
namespace FieldTarget.CylinderThesis.Ellipse.Corners.Census
open Finset ArithmeticFunction
variable {N d m t : ℕ}


def assignments (q m : ℕ) := {v : Fin q → ℕ | weight v = m}

def slotMark (k : ℕ) (v : Fin (d+2) → ℕ) : Mark d :=
  (Fin.tail (Fin.tail v), 2 * ((3^k * Fin.tail v 0 : ℕ) : ℤ) * chi (v 0))

theorem slots_weight (v : Fin (d+2) → ℕ) :
    weight v = weight (Fin.tail (Fin.tail v)) * Fin.tail v 0 * v 0 := by
  simp only [weight,Fin.prod_univ_succ,Fin.tail]
  ac_rfl

theorem slot_member (k : ℕ) {v : Fin (d+2) → ℕ} (hv : v ∈ assignments (d+2) m) :
    slotMark k v ∈ marks d (3^k*m) := by
  refine ⟨3^k * Fin.tail v 0,v 0,?_,rfl⟩
  change weight (Fin.tail (Fin.tail v)) * _ * _ = _
  change weight v = m at hv
  rw [← hv,slots_weight]
  ac_rfl

theorem units_of_slots (h3 : ¬3 ∣ m) {q : ℕ} {v : Fin q → ℕ}
    (hv : v ∈ assignments q m) (i : Fin q) : chi (v i) = 1 ∨ chi (v i) = -1 := by
  apply chi_unit
  intro h
  apply h3
  change weight v = m at hv
  rw [← hv]
  exact dvd_trans h (dvd_prod_of_mem v (mem_univ i))

theorem slots_inj (k : ℕ) (hm : 0 < m) (h3 : ¬3 ∣ m) :
    Set.InjOn (slotMark (d:=d) k) (assignments (d+2) m) := by
  intro u hu v hv he
  have hx : Fin.tail (Fin.tail u) = Fin.tail (Fin.tail v) := congrArg Prod.fst he
  have hb : Fin.tail u 0 = Fin.tail v 0 := by
    have h := congrArg Prod.snd he
    simp only [slotMark] at h
    have hpos : (0:ℤ) < 3^k := by positivity
    have h' : (Fin.tail u 0:ℤ) * chi (u 0) = (Fin.tail v 0:ℤ) * chi (v 0) := by
      push_cast at h
      simp only [mul_assoc] at h
      exact mul_left_cancel₀ hpos.ne' (mul_left_cancel₀ (by decide : (2:ℤ) ≠ 0) h)
    rcases units_of_slots h3 hu 0 with a|a <;>
      rcases units_of_slots h3 hv 0 with b|b <;> simp [a,b] at h' <;> omega
  have ht : Fin.tail u = Fin.tail v := by
    rw [← Fin.cons_self_tail (Fin.tail u),← Fin.cons_self_tail (Fin.tail v),hx,hb]
  change weight u = m at hu
  change weight v = m at hv
  rw [slots_weight,ht] at hu
  rw [slots_weight] at hv
  have hn : weight (Fin.tail (Fin.tail v)) * Fin.tail v 0 ≠ 0 := by
    intro h
    rw [h,zero_mul] at hv
    omega
  have hc := mul_left_cancel₀ hn (hu.trans hv.symm)
  rw [← Fin.cons_self_tail u,← Fin.cons_self_tail v,ht,hc]

#print axioms slot_member
#print axioms units_of_slots
#print axioms slots_inj
end FieldTarget.CylinderThesis.Ellipse.Corners.Census
