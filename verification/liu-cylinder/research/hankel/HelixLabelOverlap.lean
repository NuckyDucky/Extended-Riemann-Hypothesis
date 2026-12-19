import HelixBlindOffset

/-! Common labels are exactly the assignments with a factor of two removed. -/
noncomputable section
namespace FieldTarget.CylinderThesis.Ellipse.Corners.Census
open Finset ArithmeticFunction
variable {N d m t : ℕ}


theorem liftA_inj (d : ℕ) : Function.Injective (liftA (d:=d)) := by
  intro v w h
  have a := congrArg (fun x : Fin (d+2) → ℕ => x 0) h
  have b := congrArg (fun x : Fin (d+2) → ℕ => Fin.tail x 0) h
  have c := congrArg (fun x : Fin (d+2) → ℕ => Fin.tail (Fin.tail x)) h
  simp only [liftA,Fin.tail_cons,Fin.cons_zero] at a b c
  have hb : Fin.tail v 0 = Fin.tail w 0 := by omega
  have htail : Fin.tail v = Fin.tail w := by
    rw [← Fin.cons_self_tail (Fin.tail v),← Fin.cons_self_tail (Fin.tail w),c,hb]
  rw [← Fin.cons_self_tail v,← Fin.cons_self_tail w,a,htail]

theorem liftB_inj (d : ℕ) : Function.Injective (liftB (d:=d)) := by
  intro v w h
  have a := congrArg (fun x : Fin (d+2) → ℕ => x 0) h
  have b := congrArg (fun x : Fin (d+2) → ℕ => Fin.tail x) h
  simp only [liftB,Fin.tail_cons,Fin.cons_zero] at a b
  have ha : v 0 = w 0 := by omega
  rw [← Fin.cons_self_tail v,← Fin.cons_self_tail w,ha,b]

def commonLabels (d m : ℕ) :=
  (liftA '' assignments (d+2) m) ∩ (liftB '' assignments (d+2) m)

def allLabels (d m : ℕ) :=
  (liftA '' assignments (d+2) m) ∪ (liftB '' assignments (d+2) m)

theorem common_preimage {x : Fin (d+2) → ℕ} (hx : x ∈ commonLabels d m) :
    ∃ u : Fin (d+2) → ℕ, 2 * weight u = m ∧ liftA (liftB u) = x := by
  obtain ⟨⟨v,hv,rfl⟩,w,_,hw⟩ := hx
  have hc := (lift_eq_iff.mp hw.symm).1
  let u : Fin (d+2) → ℕ := Fin.cons (w 0) (Fin.tail v)
  have he : liftB u = v := by
    simp only [u,liftB,Fin.cons_zero,Fin.tail_cons,← hc,Fin.cons_self_tail]
  have hz : u ∈ assignments (d+2) (weight u) := rfl
  have hm := liftB_mem hz
  change weight (liftB u) = _ at hm
  rw [he] at hm
  exact ⟨u,hm.symm.trans hv,congrArg liftA he⟩

theorem common_even (d m : ℕ) :
    commonLabels d (2*m) = (liftA ∘ liftB) '' assignments (d+2) m := by
  ext x
  constructor
  · intro hx
    obtain ⟨u,hu,h⟩ := common_preimage hx
    exact ⟨u,show weight u = m by omega,h⟩
  · rintro ⟨u,hu,rfl⟩
    refine ⟨⟨liftB u,liftB_mem hu,rfl⟩,liftA u,liftA_mem hu,?_⟩
    simp only [Function.comp_apply,liftA,liftB,Fin.cons_zero,Fin.tail_cons]

theorem common_odd (d : ℕ) (hm : ¬2 ∣ m) : commonLabels d m = ∅ := by
  apply Set.eq_empty_of_forall_notMem
  intro x hx
  obtain ⟨u,hu,_⟩ := common_preimage hx
  exact hm ⟨weight u,hu.symm⟩

#print axioms liftA_inj
#print axioms liftB_inj
#print axioms common_preimage
#print axioms common_even
#print axioms common_odd
end FieldTarget.CylinderThesis.Ellipse.Corners.Census
