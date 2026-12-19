import HelixSingleCriterion

/-! From three axes to a cube of residues. -/
noncomputable section
namespace FieldTarget.CylinderThesis.Ellipse.Corners.Census
open Finset ArithmeticFunction
variable {N d m t : ℕ}


/-- The digit suppressed by a query with exponent n on this axis. -/
def missed (n : ℕ) : Fin 3 := ⟨(3 - n%3)%3, by omega⟩

def digit (n : ℕ) : Fin 3 := ⟨n%3,by omega⟩

theorem missed_iff (n m : ℕ) : digit m ≠ missed n ↔ ¬3 ∣ m+n := by
  simp only [Ne,Fin.ext_iff,digit,missed]
  omega

def hits (e : Fin 3 → ℕ) (a b c : Fin 3) : Prop :=
  a ≠ missed (e 0) ∧ b ≠ missed (e 1) ∧ c ≠ missed (e 2)

instance (e : Fin 3 → ℕ) (a b c : Fin 3) : Decidable (hits e a b c) := by
  unfold hits
  infer_instance

theorem hits_iff (e x : Fin 3 → ℕ) :
    hits e (digit (x 0)) (digit (x 1)) (digit (x 2)) ↔ chi (weight (x+e)) ≠ 0 := by
  rw [hits,missed_iff,missed_iff,missed_iff,detectable]
  constructor
  · intro h i
    fin_cases i
    · exact h.1
    · exact h.2.1
    · exact h.2.2
  · exact fun h => ⟨h 0,h 1,h 2⟩

def realiseDigit (p : ℕ) (a : Fin 3) : ℕ :=
  if a = 0 then 3 else if a = 1 then 1 else p

theorem three_weight (x : Fin 3 → ℕ) : weight x = x 0*x 1*x 2 := by
  rw [weight,Fin.prod_univ_three,mul_assoc]

/-- Distinct primes 2, 5 and 11 supply all choices of digit two.
Every zero costs one factor of three. -/
theorem digit_witness (a b c : Fin 3) :
    ∃ x : Fin 3 → ℕ, digit (x 0) = a ∧ digit (x 1) = b ∧ digit (x 2) = c ∧
      ((a ≠ 0 ∧ (b ≠ 0 ∨ c ≠ 0)) → weight x ∣ 330) ∧
      ((b ≠ 0 ∨ c ≠ 0) → weight x ∣ 990) := by
  have ht : ∀ a b c : Fin 3,
      digit (realiseDigit 2 a) = a ∧ digit (realiseDigit 5 b) = b ∧ digit (realiseDigit 11 c) = c ∧
      ((a ≠ 0 ∧ (b ≠ 0 ∨ c ≠ 0)) → realiseDigit 2 a * realiseDigit 5 b * realiseDigit 11 c ∣ 330) ∧
      ((b ≠ 0 ∨ c ≠ 0) → realiseDigit 2 a * realiseDigit 5 b * realiseDigit 11 c ∣ 990) := by
    decide +kernel
  refine ⟨![realiseDigit 2 a,realiseDigit 5 b,realiseDigit 11 c],?_⟩
  rw [three_weight]
  exact ht a b c

/-- Any two queries miss some common point of a three by three square,
even when its all-zero corner is removed. -/
theorem hide_square (e f : Fin 3 → ℕ) :
    ∃ b c : Fin 3, (b ≠ 0 ∨ c ≠ 0) ∧
      (b = missed (e 1) ∨ c = missed (e 2)) ∧ (b = missed (f 1) ∨ c = missed (f 2)) := by
  by_cases h : missed (e 1) = 0
  · by_cases k : missed (f 1) = 0
    · exact ⟨0,1,Or.inr (by decide),Or.inl h.symm,Or.inl k.symm⟩
    · exact ⟨_,_,Or.inl k,Or.inr rfl,Or.inl rfl⟩
  · exact ⟨_,_,Or.inl h,Or.inl rfl,Or.inr rfl⟩

#print axioms missed_iff
#print axioms hits_iff
#print axioms three_weight
#print axioms digit_witness
#print axioms hide_square
end FieldTarget.CylinderThesis.Ellipse.Corners.Census
