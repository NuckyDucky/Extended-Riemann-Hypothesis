import PrimeOrbSmallCut29

/-!
# Width five with seven columns

Only the ordered cuts at lengths 2 and 25 in the two orientations
are used. The end pairs must each contain at least three columns.
Exactly one middle column remains. Its side determines which long
cut falls four rows short.
-/
noncomputable section
namespace PrimeOrb.SmallCut
open Finset FieldTarget FieldTarget.AxisTables FieldTarget.CylinderTest
open OAI.NumberTheory.Transcendence.Tensor.Diagonal.Crossing
set_option maxHeartbeats 3000000
set_option maxRecDepth 6000

private theorem six_bins (a b c d e f : ℕ) (total : 7 = a+b+c+d+e+f)
    (small : 64 ≤ a+4*b+16*c+48*d+12*e+3*f ∧ 64 ≤ 3*a+12*b+48*c+16*d+4*e+f)
    (large : 800 ≤ a+4*b+16*c+64*d+256*e+325*f ∧
      800 ≤ 325*a+256*b+64*c+16*d+4*e+f) : False := by
  obtain ⟨s,t⟩ := small
  obtain ⟨u,v⟩ := large
  have lo : 1 ≤ c+d := by
    by_contra! h
    have : c+d ≤ 0 := Nat.le_of_lt_succ h
    linarith only [total,s,t,this,Nat.zero_le a,Nat.zero_le f]
  have hi : c+d ≤ 2 := by
    by_contra! h
    have : 3 ≤ c+d := h
    linarith only [total,u,v,this,Nat.zero_le b,Nat.zero_le e]
  have lhs : 3 ≤ a+b := by
    by_contra! h
    have : a+b ≤ 2 := Nat.le_of_lt_succ h
    linarith only [total,hi,v,this,Nat.zero_le b,Nat.zero_le d,Nat.zero_le f]
  have rhs : 3 ≤ e+f := by
    by_contra! h
    have : e+f ≤ 2 := Nat.le_of_lt_succ h
    linarith only [total,hi,u,this,Nat.zero_le a,Nat.zero_le c,Nat.zero_le e]
  have l : a+b = 3 := by omega
  have r : e+f = 3 := by omega
  have mid : c+d = 1 := by omega
  by_cases hc : c = 0
  · have hd : d = 1 := by omega
    have g : a = 0 ∧ f = 0 := by omega
    omega
  · have hd : d = 0 := by omega
    have g : a = 0 ∧ f = 0 := by omega
    omega

theorem at5 (t : Fin 7 → Term 5) (ht : ∀ i, Binary (t i)) : Separates 33 t := by
  by_contra bad
  let v := fun i => (t i).v
  have hv (i) : v i ≤ 5 := (Nat.le_add_left _ _).trans (t i).width
  have total : (∑ _i : Fin 7, (1:ℕ)) =
      1*count v 0 + 1*count v 1 + 1*count v 2 + 1*count v 3 + 1*count v 4 + 1*count v 5 := by
    simp only [count, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    have hi := hv i
    generalize v i = y at hi ⊢
    interval_cases y <;> decide
  simp only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul,mul_one,one_mul] at total
  have cost2 : (∑ i, charge 5 2 (v i)) =
      1*count v 0 + 4*count v 1 + 16*count v 2 + 48*count v 3 + 12*count v 4 + 3*count v 5 := by
    simp only [count, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    have hi := hv i
    generalize v i = y at hi ⊢
    interval_cases y <;> decide
  have rev2 : (∑ i, charge 5 2 (5-(v i))) =
      3*count v 0 + 12*count v 1 + 48*count v 2 + 16*count v 3 + 4*count v 4 + 1*count v 5 := by
    simp only [count, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    have hi := hv i
    generalize v i = y at hi ⊢
    interval_cases y <;> decide
  have h2 := floor_cost (w := 5) (by decide) (by decide) t ht bad 2 (by decide)
  change 64 ≤ (∑ i, charge 5 2 (v i)) ∧ 64 ≤ (∑ i, charge 5 2 (5-v i)) at h2
  rw [cost2, rev2] at h2
  have cost25 : (∑ i, charge 5 25 (v i)) =
      1*count v 0 + 4*count v 1 + 16*count v 2 + 64*count v 3 + 256*count v 4 + 325*count v 5 := by
    simp only [count, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    have hi := hv i
    generalize v i = y at hi ⊢
    interval_cases y <;> decide
  have rev25 : (∑ i, charge 5 25 (5-(v i))) =
      325*count v 0 + 256*count v 1 + 64*count v 2 + 16*count v 3 + 4*count v 4 + 1*count v 5 := by
    simp only [count, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    have hi := hv i
    generalize v i = y at hi ⊢
    interval_cases y <;> decide
  have h25 := floor_cost (w := 5) (by decide) (by decide) t ht bad 25 (by decide)
  change 800 ≤ (∑ i, charge 5 25 (v i)) ∧ 800 ≤ (∑ i, charge 5 25 (5-v i)) at h25
  rw [cost25, rev25] at h25
  simp only [one_mul] at h2 h25
  exact six_bins _ _ _ _ _ _ total h2 h25

#print axioms at5
end PrimeOrb.SmallCut
end

