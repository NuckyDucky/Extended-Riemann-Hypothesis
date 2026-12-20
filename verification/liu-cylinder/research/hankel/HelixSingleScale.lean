import HelixBounded

/-! Four visible examples with a single doubling axis. -/
noncomputable section
namespace FieldTarget.CylinderThesis.Ellipse.Corners.Census
open Finset ArithmeticFunction
variable {N d m t : ℕ}



open Crossing

def singleMark (a : ℕ) : Mark 1 := (fun _ => a,2)

def singleRead (a : ℕ) : GridRead 1 := draw a (singleMark a)

theorem double_list : independent [2] :=
  ⟨by decide,two_balance,by decide,trivial⟩

theorem single_valid (a : ℕ) : singleMark a ∈ marks 1 a := by
  refine ⟨1,1,?_,?_⟩
  · simp [weight,singleMark]
  · change (2:ℤ) = 2*((1:ℕ):ℤ)*chi 1
    decide

theorem single_visible (ha : 0 < m) (h3 : ¬3 ∣ m) (hle : m ≤ 5) :
    singleRead m ∈ visibleUpTo [2] 5 := by
  refine Set.mem_iUnion.mpr ⟨m,Set.mem_iUnion.mpr ⟨⟨ha,hle⟩,?_⟩⟩
  rw [← lit_image double_list ha]
  refine ⟨singleMark m,⟨single_valid m,?_⟩,rfl⟩
  change chi (weight (singleMark m).1) * (2:ℤ) * 2 ≠ 0
  have hc : chi m ≠ 0 := by rcases chi_unit h3 with h|h <;> simp [h]
  simpa [singleMark,weight] using mul_ne_zero
    (mul_ne_zero hc (by norm_num : (2:ℤ) ≠ 0)) (by norm_num : (2:ℤ) ≠ 0)

theorem single_values (ha : 0 < m) (j : Fin 1 → ℕ) :
    pairMass (singleRead m j) = 2 * ((m:ℤ)+j 0) ∧
    pairDiff (singleRead m j) = 2 * chi (m+j 0) := by
  obtain ⟨h,g⟩ := read_shift double_list ha (single_valid m) j
  have hm : weight (singleMark m).1 = m := by simp [weight,singleMark]
  have hj : weight ((singleMark m).1+j) = m+j 0 := by simp [weight,singleMark]
  rw [hm,hj] at h
  rw [hj] at g
  constructor
  · apply mul_right_cancel₀ (by positivity : (m:ℤ) ≠ 0)
    rw [singleRead,h]
    push_cast
    ring
  · rw [singleRead,g,mul_comm]
    rfl

theorem single_distinct {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hne : a ≠ b) :
    singleRead a ≠ singleRead b := by
  intro he
  have h := (single_values ha 0).1
  rw [he,(single_values hb 0).1] at h
  omega

#print axioms single_visible
#print axioms single_values
#print axioms single_distinct
end FieldTarget.CylinderThesis.Ellipse.Corners.Census
