import PrimeOrbOrdered29
import PrimeOrbMinorExact29

/-!
# Strict room at a single ordered cut suffices at small widths

Use the ordered test at any positive height with enough room. Exact
rational expansion would preclude that test. The checked sample bound
at widths 3 to 12 therefore returns a separator at height 33.
-/
noncomputable section
namespace PrimeOrb.SmallCut
open Finset FieldTarget FieldTarget.AxisTables FieldTarget.CylinderTest
open OAI.NumberTheory.Transcendence.Tensor.Diagonal.Crossing
open PrimeOrb.Triangle.Minor
set_option maxHeartbeats 2000000
set_option maxRecDepth 6000
variable {w k r : ℕ}

def charge (w k v : ℕ) := min (2^(2*v)) (Ordered.tri k * 2^(2*(w-v)))

theorem direct (z : Term w) (k : ℕ) : Ordered.rows z k ≤ charge w k z.v := by
  have h := z.width
  exact min_le_min le_rfl (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega)))

theorem mirror (z : Term w) (k : ℕ) :
    Ordered.rows (CylinderShop.flip z) k ≤ charge w k (w-z.v) := by
  have h := z.width
  change min (2^(2*z.u)) (Ordered.tri k * 2^(2*z.v)) ≤ _
  unfold charge
  rw [Nat.sub_sub_self (by omega : z.v ≤ w)]
  exact min_le_min (Nat.pow_le_pow_right (by decide) (by omega)) le_rfl

theorem any_height (hw : 0 < w) (hk : k ≤ 2^w) (t : Fin r → Term w)
    (ht : ∀ j, Binary (t j)) (room : (∑ i, Ordered.rows (t i) k) < 2^w*k) :
    ∃ C, Separates C t := by
  let m := ∑ i, Ordered.rows (t i) k
  have pos : 0 < k := Nat.pos_of_ne_zero (fun h => by simp [h] at room)
  refine ⟨3*m+1,Ordered.binary hw hk pos t ht (by omega) ?_⟩
  change (3*m+1+3)*m ≤ _
  apply le_trans _ (Nat.mul_le_mul_left _ (show m+1 ≤ 2^w*k from room))
  rw [add_mul (3*m+1) 3 m,mul_add (3*m+1) m 1, mul_one]
  omega

theorem floor_cost (hw : 3 ≤ w) (hu : w ≤ 12) (t : Fin (w+2) → Term w)
    (ht : ∀ i, Binary (t i)) (bad : ¬ Separates 33 t) (k : ℕ) (hk : k ≤ 2^w) :
    2^w*k ≤ (∑ i, charge w k (t i).v) ∧
    2^w*k ≤ (∑ i, charge w k (w-(t i).v)) := by
  have ex := (small_iff hw hu t ht).mp bad
  constructor
  · by_contra! h
    obtain ⟨C,hC⟩ := any_height (by omega) hk t ht
      ((sum_le_sum (fun i _ => direct (t i) k)).trans_lt h)
    exact exact_excludes t ex C hC
  · by_contra! h
    obtain ⟨C,hC⟩ := any_height (by omega) hk (fun i => CylinderShop.flip (t i))
      (fun i => CylinderShop.flip_binary (ht i))
      ((sum_le_sum (fun i _ => mirror (t i) k)).trans_lt h)
    exact exact_excludes t ex C (Rectangle.reverse_cut t hC)

def flag (v j : ℕ) : ℕ := if v = j then 1 else 0
def count (v : Fin r → ℕ) (j : ℕ) := ∑ i, flag (v i) j

private theorem four_bins (a b c d : ℕ) (total : 5 = a+b+c+d)
    (small : 16 ≤ a+4*b+12*c+3*d ∧ 16 ≤ 3*a+12*b+4*c+d)
    (large : 56 ≤ a+4*b+16*c+28*d ∧ 56 ≤ 28*a+16*b+4*c+d) : False := by
  have ha : a ≤ 4 := by omega
  have hd : d ≤ 4 := by omega
  interval_cases a <;> interval_cases d <;> omega

theorem at3 (t : Fin 5 → Term 3) (ht : ∀ i, Binary (t i)) : Separates 33 t := by
  by_contra bad
  let v := fun i => (t i).v
  have hv (i) : v i ≤ 3 := (Nat.le_add_left _ _).trans (t i).width
  have total : (∑ _i : Fin 5, (1:ℕ)) =
      1*count v 0 + 1*count v 1 + 1*count v 2 + 1*count v 3 := by
    simp only [count, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    have hi := hv i
    generalize v i = y at hi ⊢
    interval_cases y <;> decide
  simp only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul,mul_one,one_mul] at total
  have cost2 : (∑ i, charge 3 2 (v i)) =
      1*count v 0 + 4*count v 1 + 12*count v 2 + 3*count v 3 := by
    simp only [count, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    have hi := hv i
    generalize v i = y at hi ⊢
    interval_cases y <;> decide
  have rev2 : (∑ i, charge 3 2 (3-(v i))) =
      3*count v 0 + 12*count v 1 + 4*count v 2 + 1*count v 3 := by
    simp only [count, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    have hi := hv i
    generalize v i = y at hi ⊢
    interval_cases y <;> decide
  have h2 := floor_cost (w := 3) (by decide) (by decide) t ht bad 2 (by decide)
  change 16 ≤ (∑ i, charge 3 2 (v i)) ∧ 16 ≤ (∑ i, charge 3 2 (3-v i)) at h2
  rw [cost2, rev2] at h2
  have cost7 : (∑ i, charge 3 7 (v i)) =
      1*count v 0 + 4*count v 1 + 16*count v 2 + 28*count v 3 := by
    simp only [count, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    have hi := hv i
    generalize v i = y at hi ⊢
    interval_cases y <;> decide
  have rev7 : (∑ i, charge 3 7 (3-(v i))) =
      28*count v 0 + 16*count v 1 + 4*count v 2 + 1*count v 3 := by
    simp only [count, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    have hi := hv i
    generalize v i = y at hi ⊢
    interval_cases y <;> decide
  have h7 := floor_cost (w := 3) (by decide) (by decide) t ht bad 7 (by decide)
  change 56 ≤ (∑ i, charge 3 7 (v i)) ∧ 56 ≤ (∑ i, charge 3 7 (3-v i)) at h7
  rw [cost7, rev7] at h7
  simp only [one_mul] at h2 h7
  exact four_bins _ _ _ _ total h2 h7

#print axioms at3
#print axioms floor_cost
end PrimeOrb.SmallCut
end

