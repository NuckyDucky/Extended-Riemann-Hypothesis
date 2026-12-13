import OrientedPrimeTable
import DeterminantBudget

/-!
# Sharp determinant bound for oriented congruences

A pair of integers represents a sample if every prescribed p^a divides the
corresponding signed linear form. The minimum nonzero absolute determinant
|x²−y²| is precisely the sampled prime product. The symmetric table attains
it and also minimizes the row height |x|+|y| among nondegenerate pairs.
-/

namespace FieldTarget.PrimePairs.CylinderDet

open Finset Real

variable (S : Finset Nat.Primes) (tag : Nat.Primes → Bool) (a : Nat.Primes → ℕ)

def signedForm (x y : ℤ) (b : Bool) := if b then x - y else x + y

def Lift (x y : ℤ) : Prop := ∀ p ∈ S, (p.val : ℤ) ^ a p ∣ signedForm x y (tag p)

theorem lift_iff (x y : ℤ) :
    Lift S tag a x y ↔ ∀ b, side S tag a b ∣ signedForm x y b := by
  constructor
  · intro hl b
    apply Finset.prod_dvd_of_coprime
    · intro p _ q _ hne
      apply IsCoprime.pow
      rw [Int.isCoprime_iff_nat_coprime, Int.natAbs_natCast, Int.natAbs_natCast]
      exact (Nat.coprime_primes p.property q.property).mpr (fun h => hne (Subtype.ext h))
    · intro p h
      obtain ⟨hs, ht⟩ := mem_filter.mp h
      rw [← ht]
      exact hl p hs
  · intro hs p hp
    exact (dvd_prod_of_mem (fun q : Nat.Primes => (q.val : ℤ) ^ a q)
      (show p ∈ S.filter (fun q => tag q = tag p) from mem_filter.mpr ⟨hp, rfl⟩)).trans (hs (tag p))

variable {S tag a} {x y : ℤ}

theorem det_dvd_lift (hl : Lift S tag a x y) : (table S a).det ∣ x^2 - y^2 := by
  have h := (lift_iff S tag a x y).mp hl
  rw [← side_mul S tag a]
  calc
    _ ∣ (x - y) * (x + y) := mul_dvd_mul (h true) (h false)
    _ = _ := by ring

theorem lift_min (hl : Lift S tag a x y) (hne : x^2 - y^2 ≠ 0) :
    (table S a).det ≤ |x^2 - y^2| := by
  have hd := det_dvd_lift hl
  exact Int.le_of_dvd (abs_pos.mpr hne) ((dvd_abs _ _).mpr hd)

theorem lift_height (hl : Lift S tag a x y) (hne : x^2 - y^2 ≠ 0) :
    max (side S tag a true) (side S tag a false) ≤ |x| + |y| := by
  have h := (lift_iff S tag a x y).mp hl
  have ht : x - y ≠ 0 := fun he => hne (by rw [sub_eq_zero.mp he, sub_self])
  have hf : x + y ≠ 0 := fun he => hne (by rw [eq_neg_of_add_eq_zero_left he]; ring)
  apply max_le
  · exact (Int.le_of_dvd (abs_pos.mpr ht) ((dvd_abs _ _).mpr (h true))).trans (abs_sub x y)
  · exact (Int.le_of_dvd (abs_pos.mpr hf) ((dvd_abs _ _).mpr (h false))).trans (abs_add_le x y)

theorem bill_le_lift (hl : Lift S tag a x y) (hne : x^2 - y^2 ≠ 0) :
    bill S a ≤ log |((x^2 - y^2 : ℤ) : ℝ)| := by
  apply Real.log_le_log
  · exact_mod_cast det_pos S a
  · exact_mod_cast lift_min hl hne

variable (S tag a) (h2 : ∀ p ∈ S, 2 < p.val)

include h2

theorem attaining :
    let x := oriented S tag a 0 0
    let y := oriented S tag a 0 1
    Lift S tag a x y ∧ x^2 - y^2 = (table S a).det ∧
      |x| + |y| = max (side S tag a true) (side S tag a false) := by
  have ht := side_odd S tag a h2 true
  have hf := side_odd S tag a h2 false
  obtain ⟨h, h'⟩ := halves ht hf
  have hp (b : Bool) : 0 < side S tag a b :=
    prod_pos fun p _ => pow_pos (Int.natCast_pos.mpr p.property.pos) _
  dsimp only
  refine ⟨(lift_iff S tag a _ _).mpr ?_, ?_, ?_⟩
  · intro b
    cases b
    · exact dvd_of_eq h'.symm
    · exact dvd_of_eq h.symm
  · have hd := det_oriented S tag a h2
    rw [oriented, symmetric, Matrix.det_fin_two_of] at hd
    rw [pow_two, pow_two]
    exact hd
  · have h0 : 0 ≤ oriented S tag a 0 0 := by
      change 0 ≤ (side S tag a true + side S tag a false)/2
      have := hp true
      have := hp false
      omega
    rw [abs_of_nonneg h0]
    exact row_height ht hf

theorem bill_lt_iff_lift (z : ℝ) :
    bill S a < z ↔ ∃ x y : ℤ, Lift S tag a x y ∧ x^2 - y^2 ≠ 0 ∧
      log |((x^2 - y^2 : ℤ) : ℝ)| < z := by
  constructor
  · intro h
    obtain ⟨hl, hd, _⟩ := attaining S tag a h2
    refine ⟨_, _, hl, ?_, ?_⟩
    · rw [hd]
      exact (det_pos S a).ne'
    · rw [hd, abs_of_pos (show 0 < ((table S a).det : ℝ) by exact_mod_cast det_pos S a)]
      exact h
  · rintro ⟨x, y, hl, hn, h⟩
    exact (bill_le_lift hl hn).trans_lt h

end FieldTarget.PrimePairs.CylinderDet

#print axioms FieldTarget.PrimePairs.CylinderDet.lift_iff
#print axioms FieldTarget.PrimePairs.CylinderDet.det_dvd_lift
#print axioms FieldTarget.PrimePairs.CylinderDet.lift_min
#print axioms FieldTarget.PrimePairs.CylinderDet.lift_height
#print axioms FieldTarget.PrimePairs.CylinderDet.bill_le_lift
#print axioms FieldTarget.PrimePairs.CylinderDet.attaining
#print axioms FieldTarget.PrimePairs.CylinderDet.bill_lt_iff_lift
