import HelixLiftValues

/-! What if the ellipse label is missing? -/
noncomputable section
namespace FieldTarget.CylinderThesis.Ellipse.Corners.Census
open Finset ArithmeticFunction
variable {N d m t : ℕ}


variable {ps : List ℕ}

/-- True selects the first ellipse, false selects the second. -/
def liftLabel (a : Bool) (v : Fin (d+2) → ℕ) := if a then liftA v else liftB v

def oneTrace (k m : ℕ) (a : Bool) (v : Fin (d+2) → ℕ) (j : Fin d → ℕ) : ℤ :=
  if a then (slotGrid k m v j).1 else (slotGrid k m v j).2

theorem lift_mem {v : Fin (d+2) → ℕ} (hv : v ∈ assignments (d+2) m) (a : Bool) :
    liftLabel a v ∈ assignments (d+2) (2*m) := by
  cases a
  · exact liftB_mem hv
  · exact liftA_mem hv

theorem lift_trace (hi : independent ps) (k : ℕ) (hm : 0 < m) (h3 : ¬3 ∣ m)
    {v : Fin (ps.length+2) → ℕ} (hv : v ∈ assignments (ps.length+2) m)
    (a : Bool) (j : Fin ps.length → ℕ) :
    (slotGrid k (2*m) (liftLabel a v) j).1 = 2 * oneTrace k m a v j := by
  obtain ⟨ha,hb⟩ := lift_values hi k hm h3 hv j
  cases a
  · exact congrArg Prod.fst hb
  · exact congrArg Prod.fst ha

/-- A single offset distinguishes exactly the same labelled readings as all offsets. -/
theorem blind_offset (hi : independent ps) (k : ℕ) (hm : 0 < m) (h3 : ¬3 ∣ m) :
    ∃ z, (∀ i, z i ≤ (pairedSet ps (3^k*(2*m)) (· ≠ 0)).ncard.choose 2) ∧
      ∀ v ∈ assignments (ps.length+2) m, ∀ w ∈ assignments (ps.length+2) m,
        ∀ a b : Bool, oneTrace k m a v (turns z) = oneTrace k m b w (turns z) ↔
          liftLabel a v = liftLabel b w := by
  have hn : 0 < 3^k*(2*m) := by positivity
  have hj := slot_bijection hi k (by positivity : 0 < 2*m) (twice_coprime h3)
  obtain ⟨z,hz,h⟩ := at_height hi hn (by decide : (2:ℤ) ≠ 0)
  refine ⟨z,hz,?_⟩
  intro v hv w hw a b
  constructor
  · intro he
    apply hj.injOn (lift_mem hv a) (lift_mem hw b)
    apply h (hj.mapsTo (lift_mem hv a)) (hj.mapsTo (lift_mem hw b))
    simp only [sample_left,lift_trace hi k hm h3 hv,lift_trace hi k hm h3 hw,he]
  · intro he
    have h1 := lift_trace hi k hm h3 hv a (turns z)
    rw [he,lift_trace hi k hm h3 hw] at h1
    omega

theorem same_trace_iff (hi : independent ps) (k : ℕ) (hm : 0 < m) (h3 : ¬3 ∣ m)
    {v w : Fin (ps.length+2) → ℕ}
    (hv : v ∈ assignments (ps.length+2) m) (hw : w ∈ assignments (ps.length+2) m)
    (a b : Bool) :
    oneTrace k m a v = oneTrace k m b w ↔ liftLabel a v = liftLabel b w := by
  constructor
  · intro h
    obtain ⟨z,_,hz⟩ := blind_offset hi k hm h3
    exact (hz v hv w hw a b).mp (congrFun h (turns z))
  · intro h
    funext j
    have h1 := lift_trace hi k hm h3 hv a j
    rw [h,lift_trace hi k hm h3 hw] at h1
    omega

theorem twin_iff (hi : independent ps) (k : ℕ) (hm : 0 < m) (h3 : ¬3 ∣ m)
    {v w : Fin (ps.length+2) → ℕ}
    (hv : v ∈ assignments (ps.length+2) m) (hw : w ∈ assignments (ps.length+2) m) :
    oneTrace k m true v = oneTrace k m false w ↔
      v 0 = 2 * w 0 ∧ 2 * Fin.tail v 0 = Fin.tail w 0 ∧
        Fin.tail (Fin.tail v) = Fin.tail (Fin.tail w) :=
  (same_trace_iff hi k hm h3 hv hw true false).trans lift_eq_iff

#print axioms lift_mem
#print axioms lift_trace
#print axioms blind_offset
#print axioms same_trace_iff
#print axioms twin_iff
end FieldTarget.CylinderThesis.Ellipse.Corners.Census
