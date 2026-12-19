import HelixHeights

/-!
Extract the linear coefficients of an integer product using a single
evaluation. All higher terms are retained in an exact integral remainder.
-/
noncomputable section
namespace FieldTarget.CylinderThesis.Ellipse.Corners
open Crossing Finset
variable {d : ℕ}

theorem linear_product (a b : Fin d → ℤ) (t : ℤ) (s : Finset (Fin d)) :
    ∃ z : ℤ, (∏ i ∈ s, (a i + t*b i)) = (∏ i ∈ s, a i) +
      t * (∑ i ∈ s, b i * ∏ j ∈ s.erase i, a j) + t^2*z := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert i s hi ih =>
    obtain ⟨z,hz⟩ := ih
    let c := ∑ j ∈ s, b j * ∏ l ∈ s.erase j, a l
    have hc : (∑ j ∈ s, b j * ∏ l ∈ (insert i s).erase j, a l) = a i * c := by
      unfold c
      rw [Finset.mul_sum]
      refine sum_congr rfl ?_
      intro j hj
      have hji : j ≠ i := ne_of_mem_of_not_mem hj hi
      rw [erase_insert_of_ne hji.symm,prod_insert (notMem_mono (erase_subset j s) hi)]
      ring
    refine ⟨(a i+t*b i)*z+b i*c,?_⟩
    rw [prod_insert hi,prod_insert hi,sum_insert hi,erase_insert hi,hc,hz]
    unfold c
    ring

/-- Successive least nonnegative digits. Works even when the input is negative. -/
def digit (B : ℤ) (y : ℤ) : ℕ → ℤ
  | 0 => y % B
  | j+1 => digit B (y / B) j

def encode (B : ℤ) (r : Fin d → ℤ) := ∑ i, B^i.val * r i

theorem digits {B : ℤ} (hb : 0 < B) (r : Fin d → ℤ)
    (hr : ∀ i, 0 ≤ r i ∧ r i < B) (z : ℤ) (i : Fin d) :
    digit B (encode B r + B^d*z) i.val = r i := by
  induction d with
  | zero => exact Fin.elim0 i
  | succ d ih =>
    let tail := fun j : Fin d => r j.succ
    have h : encode B r + B^(d+1)*z = r 0 + B*(encode B tail + B^d*z) := by
      unfold encode tail
      rw [Fin.sum_univ_succ,mul_add,Finset.mul_sum]
      simp only [Fin.val_zero,pow_zero,one_mul,Fin.val_succ,pow_succ',mul_assoc,add_assoc]
    rw [h]
    refine Fin.cases ?_ (fun j => ?_) i
    · exact (Int.add_mul_emod_self_left _ _ _).trans
        (Int.emod_eq_of_lt (hr 0).1 (hr 0).2)
    · simp only [Fin.val_succ,digit,Int.add_mul_ediv_left _ _ hb.ne',
        Int.ediv_eq_zero_of_lt (hr 0).1 (hr 0).2,zero_add]
      exact ih tail (fun j => hr j.succ) j

#print axioms linear_product
#print axioms digits
end FieldTarget.CylinderThesis.Ellipse.Corners
