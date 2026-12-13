import CylinderRectangle

/-!
# A simultaneous lower bound for mixed rectangular products

After reflection the two directions give a single parameter s from
0 to 2w. A term has a geometric bound on each side of s = 2v.
Summing the necessary estimates gives 2w+1 < 6r for every successful list.
-/
noncomputable section
open Finset Filter
open OAI.NumberTheory.Transcendence.Tensor.Diagonal.Crossing
open scoped Classical

namespace FieldTarget.CylinderTest
open AxisTables


variable {w r : ℕ}

/-- The minimum number of integer equations in the two constructions,
scaled to keep the same right hand side at every aspect ratio. -/
def load (t : Term w) (s : ℕ) : ℕ :=
  min (2^(2*t.v + (2*w-s))) (2^(2*t.u+s))

def Full (t : Fin r → Term w) : Prop :=
  ∀ s ≤ 2*w, 2^(2*w) < 2 * ∑ j, load (t j) s

theorem load_right (t : Term w) {s : ℕ} (hs : w ≤ s) (hu : s ≤ 2*w) :
    load t s = rows t (s-w) * 2^(2*w-s) := by
  unfold load rows
  rw [min_mul_of_nonneg _ _ (by positivity),← pow_add,← pow_add]
  rw [show 2*(t.u+(s-w))+(2*w-s) = 2*t.u+s by omega]

theorem load_left (t : Term w) {s : ℕ} (hs : s ≤ w) :
    load t s = rows (CylinderShop.flip t) (w-s) * 2^s := by
  unfold load rows
  rw [min_mul_of_nonneg _ _ (by positivity),← pow_add,← pow_add,min_comm]
  change min _ _ = min (2^(2*t.u+s)) (2^(2*(t.v+(w-s))+s))
  rw [show 2*(t.v+(w-s))+s = 2*t.v+(2*w-s) by omega]

theorem full (hw : 0 < w) (t : Fin r → Term w) (ht : ∀ j, Binary (t j))
    (h : ¬ Separates 6 t) : Full t := by
  intro s hs
  by_cases p : w ≤ s
  · have cov : Covers t := of_not_not (fun e => h (of_missing_scale hw t ht e))
    have g := Nat.mul_lt_mul_of_pos_right (cov (s-w) (by omega))
      (show 0 < (2:ℕ)^(2*w-s) by positivity)
    rw [← pow_add,show w+(s-w)+(2*w-s) = 2*w by omega,mul_assoc,sum_mul] at g
    simpa only [load_right _ p hs] using g
  · have cov : Covers (fun j => CylinderShop.flip (t j)) := by
      by_contra e
      exact h (reverse_cut t (of_missing_scale hw _ (fun j => CylinderShop.flip_binary (ht j)) e))
    have g := Nat.mul_lt_mul_of_pos_right (cov (w-s) (by omega))
      (show 0 < (2:ℕ)^s by positivity)
    rw [← pow_add,show w+(w-s)+s = 2*w by omega,mul_assoc,sum_mul] at g
    simpa only [load_left _ (le_of_not_ge p)] using g

private theorem geom (n : ℕ) : ∑ i ∈ range n, (2:ℕ)^i < 2^n := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ,pow_succ]; omega

private theorem revgeom (m n : ℕ) (h : n ≤ m+1) :
    ∑ i ∈ range n, (2:ℕ)^(m-i) < 2^(m+1) := by
  have lo : (∑ i ∈ range n, (2:ℕ)^(m-i)) ≤ ∑ i ∈ range (m+1), (2:ℕ)^(m-i) :=
    sum_le_sum_of_subset (range_mono h)
  apply lo.trans_lt
  have he := Finset.sum_range_reflect (fun i => (2:ℕ)^i) (m+1)
  simpa only [Nat.add_sub_cancel] using he.trans_lt (geom (m+1))

theorem area (t : Term w) : ∑ s ∈ range (2*w+1), load t s < 3*2^(2*w) := by
  have width := t.width
  have left : (∑ s ∈ range (2*t.v), load t s) < 2^(2*w) := by
    calc
      _ ≤ ∑ s ∈ range (2*t.v), (2:ℕ)^(2*t.u+s) := sum_le_sum fun _ _ => min_le_right _ _
      _ = 2^(2*t.u) * ∑ s ∈ range (2*t.v), (2:ℕ)^s := by simp_rw [pow_add, mul_sum]
      _ < 2^(2*t.u) * 2^(2*t.v) := Nat.mul_lt_mul_of_pos_left (geom _) (by positivity)
      _ ≤ _ := by rw [← pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)
  have right : (∑ i ∈ range (2*w+1-2*t.v), load t (2*t.v+i)) < 2^(2*w+1) := by
    refine lt_of_le_of_lt ?_ (revgeom (2*w) (2*w+1-2*t.v) (by omega))
    apply sum_le_sum
    intro i hi
    have := mem_range.mp hi
    unfold load
    rw [show 2*t.v+(2*w-(2*t.v+i)) = 2*w-i by omega]
    exact min_le_left _ _
  have split := sum_range_add (load t) (2*t.v) (2*w+1-2*t.v)
  rw [show 2*t.v+(2*w+1-2*t.v) = 2*w+1 by omega] at split
  rw [split]
  rw [pow_succ] at right
  omega

theorem count (t : Fin r → Term w) (h : Full t) : 2*w+1 < 6*r := by
  have low : (2*w+1)*2^(2*w) < 2 * ∑ j, ∑ s ∈ range (2*w+1), load (t j) s := by
    rw [sum_comm, mul_sum]
    have p := sum_lt_sum_of_nonempty (show (range (2*w+1)).Nonempty from ⟨0,mem_range.mpr (by omega)⟩)
      (fun s hs => h s (Nat.le_of_lt_succ (mem_range.mp hs)))
    simpa only [sum_const,card_range,smul_eq_mul] using p
  have up : (∑ j, ∑ s ∈ range (2*w+1), load (t j) s) ≤ r * (3*2^(2*w)) := by
    simpa using (sum_le_sum (s := (univ : Finset (Fin r))) (fun j _ => (area (t j)).le))
  have final := low.trans_le (Nat.mul_le_mul_left 2 up)
  rw [show 2 * (r * (3 * 2^(2*w))) = 6 * r * 2^(2*w) by ring] at final
  exact lt_of_mul_lt_mul_right final (by positivity)

theorem linear (hw : 0 < w) (t : Fin r → Term w) (ht : ∀ j, Binary (t j))
    (hr : 6*r ≤ 2*w+1) : Separates 6 t :=
  of_not_not fun h => (not_lt_of_ge hr) (count t (full hw t ht h))

end FieldTarget.CylinderTest
end

#print axioms FieldTarget.CylinderTest.load_right
#print axioms FieldTarget.CylinderTest.load_left
#print axioms FieldTarget.CylinderTest.full
#print axioms FieldTarget.CylinderTest.area
#print axioms FieldTarget.CylinderTest.count
#print axioms FieldTarget.CylinderTest.linear
