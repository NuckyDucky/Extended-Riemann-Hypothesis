import Mathlib.Data.Finset.Prod
import OrbCurrent29

namespace PrimeOrb.Current29

def signed (n : ℕ) (s : Bool) : ℤ := if s then (n:ℤ) else -(n:ℤ)

theorem signed_abs (n : ℕ) (s : Bool) : (signed n s).natAbs = n := by
  cases s <;> simp [signed]

theorem signed_decide (n : ℕ) (s : Bool) (h : n = 0 → s = true) :
    decide (0 ≤ signed n s) = s := by
  cases s with
  | false =>
    have hn : n ≠ 0 := fun e => Bool.false_ne_true (h e)
    apply decide_eq_false
    change ¬ 0 ≤ -(n:ℤ)
    omega
  | true => exact decide_eq_true (by simp [signed])

/-- The two inverse numerators are even, with halves already in the grid.
Writing each half as slack plus selected widths avoids truncated subtraction. -/
theorem inverse_sites (w m n r : ℕ) (h : m+n+2*r = w) (a b : Bool) :
    ∃ x y : Site w,
      2*(x.val:ℤ) = (w:ℤ) + signed m a + signed n b ∧
      2*(y.val:ℤ) = (w:ℤ) - signed m a + signed n b := by
  let i := r + (if a then m else 0) + (if b then n else 0)
  let j := r + (if a then 0 else m) + (if b then n else 0)
  have hi : i < w+1 := by unfold i; cases a <;> cases b <;> simp <;> omega
  have hj : j < w+1 := by unfold j; cases a <;> cases b <;> simp <;> omega
  refine ⟨⟨i,hi⟩,⟨j,hj⟩,?_⟩
  dsimp only [i,j,signed]
  cases a <;> cases b <;> simp <;> omega

theorem key_exists (w j r : ℕ) (hj : j ≤ w) (hr : r ≤ min j (w-j))
    (a b : Bool) (ha : j-r = 0 → a = true) (hb : w-j-r = 0 → b = true) :
    ∃ p : Grid w, key p = (j,r,a,b) := by
  have h : j-r + (w-j-r) + 2*r = w := by omega
  obtain ⟨x,y,hx,hy⟩ := inverse_sites w (j-r) (w-j-r) r h a b
  have hA : A x y = signed (j-r) a := by unfold A; omega
  have hB : B x y = signed (w-j-r) b := by unfold B; omega
  have hu : u x y = j-r := by rw [u, hA, signed_abs]
  have hv : v x y = w-j-r := by rw [v, hB, signed_abs]
  have ht : t x y = r := by
    have hs := slack_eq x y
    rw [hu,hv] at hs
    omega
  have hU : U x y = j := by rw [U,hu,ht]; omega
  refine ⟨(x,y),?_⟩
  simp only [key, signs, hU, ht, hA, hB, signed_decide _ _ ha, signed_decide _ _ hb]

#print axioms signed_abs
#print axioms signed_decide
#print axioms inverse_sites
#print axioms key_exists
end PrimeOrb.Current29

/-! Exact sum profile with the multiplicity calculation isolated. -/
namespace PrimeOrb.Current29
open Finset

theorem exact_profile {S : Type*} [AddCommMonoid S]
    (w : ℕ) (μ : ℕ → ℕ → ℕ) (R : ℕ → ℕ → S)
    (hm : ∀ j ≤ w, ∀ r ≤ min j (w-j),
      (univ.filter (fun p : Grid w => U p.1 p.2 = j ∧ t p.1 p.2 = r)).card =
        μ (j-r) (w-j-r)) :
    (∑ p : Grid w, R (u p.1 p.2) (v p.1 p.2)) =
      ∑ j ∈ range (w+1), ∑ r ∈ range (min j (w-j)+1),
        μ (j-r) (w-j-r) • R (j-r) (w-j-r) := by
  let f := fun p : Grid w => R (u p.1 p.2) (v p.1 p.2)
  let width := fun p : Grid w => U p.1 p.2
  let slack := fun p : Grid w => t p.1 p.2
  have hwidth : ∀ p ∈ (univ : Finset (Grid w)), width p ∈ range (w+1) :=
    fun p _ => mem_range.mpr (Nat.lt_succ_of_le (width_le p.1 p.2))
  change (∑ p, f p) = _
  rw [← sum_fiberwise_of_maps_to (g := width) hwidth f]
  refine sum_congr rfl ?_
  intro j hj
  have jw := Nat.le_of_lt_succ (mem_range.mp hj)
  let J := univ.filter (fun p => width p = j)
  have hslack : ∀ p ∈ J, slack p ∈ range (min j (w-j)+1) := by
    intro p hp
    have ej : U p.1 p.2 = j := (mem_filter.mp hp).2
    have h := slack_le p.1 p.2
    rw [ej] at h
    exact mem_range.mpr (Nat.lt_succ_of_le h)
  change (∑ p ∈ J, f p) = _
  rw [← sum_fiberwise_of_maps_to (g := slack) hslack f]
  refine sum_congr rfl ?_
  intro r hr
  have hcard : (J.filter (fun p => slack p = r)).card = μ (j-r) (w-j-r) := by
    rw [show J = univ.filter (fun p => width p = j) from rfl, filter_filter]
    exact hm j jw r (Nat.le_of_lt_succ (mem_range.mp hr))
  calc
    _ = ∑ _p ∈ J.filter (fun p => slack p = r), R (j-r) (w-j-r) := by
      refine sum_congr rfl ?_
      intro p hp
      obtain ⟨pj,pr⟩ := mem_filter.mp hp
      have ej : U p.1 p.2 = j := (mem_filter.mp pj).2
      have er : t p.1 p.2 = r := pr
      unfold f
      rw [← first_load p.1 p.2, ← second_load p.1 p.2, ej, er]
    _ = _ := by rw [sum_const, hcard]

#print axioms exact_profile
end PrimeOrb.Current29

/-! Translating any symmetric site filter to the current coordinates. -/
namespace PrimeOrb.Current29
variable {w : ℕ}

private theorem abs_pair (x y : ℤ) :
    max (x+y).natAbs (y-x).natAbs = x.natAbs + y.natAbs ∧
    min (x+y).natAbs (y-x).natAbs = ((x.natAbs:ℤ) - (y.natAbs:ℤ)).natAbs := by
  by_cases hx : 0 ≤ x <;> by_cases hy : 0 ≤ y <;> omega

theorem charge_max (a b : Site w) :
    max (l a).natAbs (k b).natAbs = w - 2*t a b := by
  rw [← div_left a b, ← div_right a b, (abs_pair (A a b) (B a b)).1]
  change u a b + v a b = _
  have h := slack_eq a b
  omega

theorem charge_min (a b : Site w) :
    min (l a).natAbs (k b).natAbs = (2*(U a b:ℤ) - w).natAbs := by
  rw [← div_left a b, ← div_right a b, (abs_pair (A a b) (B a b)).2]
  have e : (u a b:ℤ) - (v a b:ℤ) = 2*(U a b:ℤ) - w := by
    have h := slack_eq a b
    unfold U
    omega
  exact congrArg Int.natAbs e

theorem charge_filter_iff (F : ℕ → Prop) (a b : Site w) :
    F (l a).natAbs ∧ F (k b).natAbs ↔
      F (w - 2*t a b) ∧ F (2*(U a b:ℤ) - w).natAbs := by
  rw [← charge_max a b, ← charge_min a b]
  rcases le_total (l a).natAbs (k b).natAbs with h|h
  · rw [max_eq_right h, min_eq_left h]
    exact and_comm
  · rw [max_eq_left h, min_eq_right h]

def Coarse (w n : ℕ) : Prop :=
  (n ≤ w-2 ∧ n%4 = (w-2)%4) ∨ ((w-2)%4 = 3 ∧ n = 1)

theorem coarse_iff (a b : Site w) :
    Coarse w (l a).natAbs ∧ Coarse w (k b).natAbs ↔
      Coarse w (w - 2*t a b) ∧ Coarse w (2*(U a b:ℤ) - w).natAbs :=
  charge_filter_iff (Coarse w) a b

theorem coarse_slack_pos (hw : 2 ≤ w) (a b : Site w)
    (h : Coarse w (l a).natAbs ∧ Coarse w (k b).natAbs) : 0 < t a b := by
  have hmax := ((coarse_iff a b).mp h).1
  unfold Coarse at hmax
  omega

#print axioms abs_pair
#print axioms charge_max
#print axioms charge_min
#print axioms charge_filter_iff
#print axioms coarse_iff
#print axioms coarse_slack_pos
end PrimeOrb.Current29

/-! For fixed j,r the only sign restriction comes from a zero current.
This gives an equality for arbitrary weights, including negative real weights. -/
namespace PrimeOrb.Current29
open Finset

def choices (n : ℕ) : Finset Bool := if n = 0 then {true} else univ
def count (n : ℕ) : ℕ := if n = 0 then 1 else 2
def copies (m n : ℕ) : ℕ := count m * count n

theorem choices_iff (n : ℕ) (b : Bool) : b ∈ choices n ↔ (n = 0 → b = true) := by
  by_cases h : n = 0 <;> simp [choices,h]

theorem choices_card (n : ℕ) : (choices n).card = count n := by
  by_cases h : n = 0 <;> simp [choices,count,h]

theorem multiplicity_eq (w j r : ℕ) (hj : j ≤ w) (hr : r ≤ min j (w-j)) :
    (univ.filter (fun p : Grid w => U p.1 p.2 = j ∧ t p.1 p.2 = r)).card =
      copies (j-r) (w-j-r) := by
  rw [copies,← choices_card,← choices_card,← card_product]
  refine card_bij (fun p _ => signs p) ?_ ?_ ?_
  · intro p hp
    obtain ⟨hu,ht⟩ := (mem_filter.mp hp).2
    rw [mem_product,choices_iff,choices_iff]
    constructor
    · intro hz
      have he := first_load p.1 p.2
      rw [hu,ht,hz,u] at he
      change decide (0 ≤ A p.1 p.2) = true
      exact decide_eq_true (by omega)
    · intro hz
      have he := second_load p.1 p.2
      rw [hu,ht,hz,v] at he
      change decide (0 ≤ B p.1 p.2) = true
      exact decide_eq_true (by omega)
  · intro x hx y hy he
    obtain ⟨ux,tx⟩ := (mem_filter.mp hx).2
    obtain ⟨uy,ty⟩ := (mem_filter.mp hy).2
    exact key_injective w (Prod.ext (ux.trans uy.symm) (Prod.ext (tx.trans ty.symm) he))
  · rintro ⟨a,b⟩ hab
    obtain ⟨ha,hb⟩ := mem_product.mp hab
    obtain ⟨p,hp⟩ := key_exists w j r hj hr a b
      ((choices_iff _ _).mp ha) ((choices_iff _ _).mp hb)
    simp only [key,Prod.mk.injEq] at hp
    exact ⟨p,mem_filter.mpr ⟨mem_univ _,hp.1,hp.2.1⟩,hp.2.2⟩

theorem profile_eq {S : Type*} [AddCommMonoid S] (w : ℕ) (R : ℕ → ℕ → S) :
    (∑ a : Site w, ∑ b : Site w, R (u a b) (v a b)) =
      ∑ j ∈ range (w+1), ∑ r ∈ range (min j (w-j)+1),
        copies (j-r) (w-j-r) • R (j-r) (w-j-r) := by
  simpa only [Grid,Fintype.sum_prod_type] using
    exact_profile w copies R (fun j hj r hr => multiplicity_eq w j r hj hr)

#print axioms choices_iff
#print axioms choices_card
#print axioms multiplicity_eq
#print axioms profile_eq
end PrimeOrb.Current29
