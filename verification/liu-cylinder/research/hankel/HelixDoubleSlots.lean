import HelixSingleCollisions

/-! Two ways to place an extra factor of two in a visible grid. -/
noncomputable section
namespace FieldTarget.CylinderThesis.Ellipse.Corners.Census
open Finset ArithmeticFunction
variable {N d m t : ℕ}


variable {ps : List ℕ}

def liftA (v : Fin (d+2) → ℕ) : Fin (d+2) → ℕ :=
  Fin.cons (v 0) (Fin.cons (2 * Fin.tail v 0) (Fin.tail (Fin.tail v)))

def liftB (v : Fin (d+2) → ℕ) : Fin (d+2) → ℕ :=
  Fin.cons (2 * v 0) (Fin.tail v)

theorem liftA_mem {v : Fin (d+2) → ℕ} (hv : v ∈ assignments (d+2) m) :
    liftA v ∈ assignments (d+2) (2*m) := by
  change weight v = m at hv
  change weight (liftA v) = 2*m
  rw [slots_weight,← hv,slots_weight v]
  simp only [liftA,Fin.tail_cons,Fin.cons_zero]
  ac_rfl

theorem liftB_mem {v : Fin (d+2) → ℕ} (hv : v ∈ assignments (d+2) m) :
    liftB v ∈ assignments (d+2) (2*m) := by
  change weight v = m at hv
  change weight (liftB v) = 2*m
  rw [slots_weight,← hv,slots_weight v]
  simp only [liftB,Fin.tail_cons,Fin.cons_zero]
  ac_rfl

theorem lift_eq_iff {v w : Fin (d+2) → ℕ} :
    liftA v = liftB w ↔
      v 0 = 2 * w 0 ∧ 2 * Fin.tail v 0 = Fin.tail w 0 ∧
        Fin.tail (Fin.tail v) = Fin.tail (Fin.tail w) := by
  constructor
  · intro h
    have a := congrArg (fun x : Fin (d+2) → ℕ => x 0) h
    have b := congrArg (fun x : Fin (d+2) → ℕ => Fin.tail x 0) h
    have c := congrArg (fun x : Fin (d+2) → ℕ => Fin.tail (Fin.tail x)) h
    simp only [liftA,liftB,Fin.tail_cons,Fin.cons_zero] at a b c
    exact ⟨a,b,c⟩
  · rintro ⟨hc,hb,hx⟩
    unfold liftA liftB
    rw [hc,hb,hx,Fin.cons_self_tail]

theorem twice_coprime (h3 : ¬3 ∣ m) : ¬3 ∣ 2*m := by
  exact mt Nat.prime_three.dvd_mul.mp (by simp [h3])

#print axioms liftA_mem
#print axioms liftB_mem
#print axioms lift_eq_iff
#print axioms twice_coprime
end FieldTarget.CylinderThesis.Ellipse.Corners.Census
