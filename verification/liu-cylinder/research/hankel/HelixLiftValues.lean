import HelixDoubleSlots

/-! Both ellipse readings become first-ellipse readings at twice the height. -/
noncomputable section
namespace FieldTarget.CylinderThesis.Ellipse.Corners.Census
open Finset ArithmeticFunction
variable {N d m t : ℕ}


variable {ps : List ℕ}

/-- Moving to double the height with unchanged axis entries doubles every height. -/
theorem double_mass (hi : independent ps) (hN : 0 < N)
    {r s : Mark ps.length} (hr : r ∈ litMarks ps.length N)
    (hs : s ∈ marks ps.length (2*N)) (hx : s.1 = r.1) (j : Fin ps.length → ℕ) :
    pairMass (draw (2*N) s j) = 2 * pairMass (draw N r j) := by
  have hu := (read_shift hi hN hr.1 j).1
  have hv := (read_shift hi (by positivity) hs j).1
  rw [hx] at hv
  apply mul_right_cancel₀ (live_mass hr)
  rw [mul_assoc,hu,hv]
  push_cast
  ring

/-- The same operation carries a scaling of the residual to every signed reading. -/
theorem scale_diff (hi : independent ps) (hN : 0 < N)
    {r s : Mark ps.length} (hr : r ∈ marks ps.length N)
    (hs : s ∈ marks ps.length (2*N)) (hx : s.1 = r.1)
    {z : ℤ} (he : s.2 = z * r.2) (j : Fin ps.length → ℕ) :
    pairDiff (draw (2*N) s j) = z * pairDiff (draw N r j) := by
  rw [(read_shift hi hN hr j).2,(read_shift hi (by positivity) hs j).2,hx,he]
  ring

theorem lift_values (hi : independent ps) (k : ℕ) (hm : 0 < m) (h3 : ¬3 ∣ m)
    {v : Fin (ps.length+2) → ℕ} (hv : v ∈ assignments (ps.length+2) m)
    (j : Fin ps.length → ℕ) :
    let a := slotGrid k m v j
    slotGrid k (2*m) (liftA v) j = (2*a.1,2*a.2) ∧
    slotGrid k (2*m) (liftB v) j = (2*a.2,a.1+a.2) := by
  have hr := slot_live k hm h3 hv
  have ha := slot_member k (liftA_mem hv)
  have hb := slot_member k (liftB_mem hv)
  have hn : 0 < 3^k*m := by positivity
  have he : 3^k*(2*m) = 2*(3^k*m) := by ac_rfl
  rw [he] at ha hb
  have xa : (slotMark k (liftA v)).1 = (slotMark k v).1 := by simp [slotMark,liftA]
  have xb : (slotMark k (liftB v)).1 = (slotMark k v).1 := by simp [slotMark,liftB]
  have da : (slotMark k (liftA v)).2 = 2 * (slotMark k v).2 := by
    simp only [slotMark,liftA,Fin.tail_cons,Fin.cons_zero]
    push_cast
    ring
  have db : (slotMark k (liftB v)).2 = -1 * (slotMark k v).2 := by
    simp only [slotMark,liftB,Fin.tail_cons,Fin.cons_zero,chi_mul,show chi 2 = -1 by decide]
    ring
  have ma := double_mass hi hn hr ha xa j
  have mb := double_mass hi hn hr hb xb j
  have sa := scale_diff hi hn hr.1 ha xa da j
  have sb := scale_diff hi hn hr.1 hb xb db j
  dsimp only [slotGrid]
  rw [he]
  unfold pairMass at ma mb
  unfold pairDiff at sa sb
  constructor <;> apply Prod.ext <;> dsimp only <;> omega

#print axioms double_mass
#print axioms scale_diff
#print axioms lift_values
end FieldTarget.CylinderThesis.Ellipse.Corners.Census
