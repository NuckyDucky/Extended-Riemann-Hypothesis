import Mathlib

/-!
A cylinder read in isolation retains its terminal contribution.
The scalar f(max p q) kernel has an exact three-number composition law
for separated supports. This statement permits arbitrary real weights f.
-/
noncomputable section
namespace GrandRH.SeamWords
open Finset

@[ext] structure Piece where
  d : ℝ
  g : ℝ
  energy : ℝ

def Piece.join (A B : Piece) : Piece :=
  ⟨A.d+B.d, A.g+B.g, A.energy+B.energy+2*A.d*B.g⟩

theorem assoc (A B C : Piece) :
    (A.join B).join C = A.join (B.join C) := by
  ext <;> simp only [Piece.join] <;> ring

def kernel (f a : ℕ → ℝ) (p q : ℕ) := f (max p q)*(a p*a q)
def read (f a : ℕ → ℝ) (S : Finset ℕ) : Piece :=
  ⟨∑ p ∈ S, a p, ∑ p ∈ S, f p*a p, ∑ p ∈ S, ∑ q ∈ S, kernel f a p q⟩

theorem separated (f a : ℕ → ℝ) (S T : Finset ℕ) (h : ∀ p ∈ S, ∀ q ∈ T, p < q) :
    read f a (S ∪ T) = (read f a S).join (read f a T) := by
  have dis : Disjoint S T := disjoint_left.mpr fun p hp hq => (lt_irrefl p) (h p hp p hq)
  have left : (∑ p ∈ S, ∑ q ∈ T, kernel f a p q) = (∑ p ∈ S, a p)*(∑ q ∈ T, f q*a q) := by
    rw [sum_mul]
    refine sum_congr rfl fun p hp => ?_
    rw [mul_sum]
    refine sum_congr rfl fun q hq => ?_
    rw [kernel,max_eq_right (h p hp q hq).le]
    ring
  have right : (∑ q ∈ T, ∑ p ∈ S, kernel f a q p) = ∑ p ∈ S, ∑ q ∈ T, kernel f a p q := by
    rw [sum_comm]
    refine sum_congr rfl fun p _ => sum_congr rfl fun q _ => ?_
    rw [kernel,kernel,max_comm q p,mul_comm (a q) (a p)]
  ext <;> simp only [read,Piece.join,sum_union dis,sum_add_distrib]
  rw [right,left]
  ring

/-- Attach the same left and right context to two possible interior words. -/
theorem context (P A B Q : Piece) :
    ((P.join A).join Q).energy - ((P.join B).join Q).energy =
    A.energy - B.energy + 2*P.d*(A.g-B.g) + 2*(A.d-B.d)*Q.g := by
  simp only [Piece.join]
  ring

theorem equivalent (P A B Q : Piece) (hd : A.d = B.d) (hg : A.g = B.g) :
    ((P.join A).join Q).energy - ((P.join B).join Q).energy =
    A.energy - B.energy := by
  rw [context,hd,hg]
  ring

theorem pay_early (A B Q : Piece) :
    (A.join Q).energy < (B.join Q).energy ↔
    A.energy-B.energy < 2*(B.d-A.d)*Q.g := by
  simp only [Piece.join]
  constructor <;> intro h <;> linarith

/-- Complete a square in the unknown later increment. -/
theorem split_square (a b m : ℝ) (hm : 0 < m) :
    m*a^2 + 2*a*b = m*(a+b/m)^2 - b^2/m := by
  field_simp
  ring

def cancelled (x y : ℝ) := (|x|+|y|-|x+y|)/2

theorem merge_abs (x y : ℝ) :
    0 ≤ cancelled x y ∧ cancelled x y ≤ min |x| |y| := by
  unfold cancelled
  have a := abs_add_le x y
  have b := abs_add_le (x+y) (-y)
  have c := abs_add_le (x+y) (-x)
  rw [show x+y + -y = x by ring, abs_neg] at b
  rw [show x+y + -x = y by ring, abs_neg] at c
  exact ⟨by linarith,le_min (by linarith) (by linarith)⟩

theorem merge_cases (x y : ℝ) :
    cancelled x y = if x*y < 0 then min |x| |y| else 0 := by
  unfold cancelled
  rcases le_total 0 x with hx|hx <;> rcases le_total 0 y with hy|hy
  · rw [ite_eq_right (not_lt.mpr (mul_nonneg hx hy)),abs_of_nonneg hx,abs_of_nonneg hy,
      abs_of_nonneg (add_nonneg hx hy)]
    ring
  · rw [abs_of_nonneg hx,abs_of_nonpos hy]
    by_cases h : x*y < 0
    · rw [ite_eq_left h]
      rcases le_total 0 (x+y) with a|a
      · rw [abs_of_nonneg a,min_eq_right (by linarith)]
        ring
      · rw [abs_of_nonpos a,min_eq_left (by linarith)]
        ring
    · rw [ite_eq_right h]
      have : x=0 ∨ y=0 := mul_eq_zero.mp (le_antisymm (mul_nonpos_of_nonneg_of_nonpos hx hy) (not_lt.mp h))
      rcases this with rfl|rfl <;> simp [abs_of_nonneg hx,abs_of_nonpos hy]
  · rw [abs_of_nonpos hx,abs_of_nonneg hy]
    by_cases h : x*y < 0
    · rw [ite_eq_left h]
      rcases le_total 0 (x+y) with a|a
      · rw [abs_of_nonneg a,min_eq_left (by linarith)]
        ring
      · rw [abs_of_nonpos a,min_eq_right (by linarith)]
        ring
    · rw [ite_eq_right h]
      have : x=0 ∨ y=0 := mul_eq_zero.mp (le_antisymm (mul_nonpos_of_nonpos_of_nonneg hx hy) (not_lt.mp h))
      rcases this with rfl|rfl <;> simp [abs_of_nonneg hy,abs_of_nonpos hx]
  · rw [ite_eq_right (not_lt.mpr (mul_nonneg_of_nonpos_of_nonpos hx hy)),
      abs_of_nonpos hx,abs_of_nonpos hy,abs_of_nonpos (add_nonpos hx hy)]
    ring

/-- Recursing through different binary trees does not alter total cancellation. -/
theorem tree (x y z : ℝ) :
    cancelled x y + cancelled (x+y) z = cancelled y z + cancelled x (y+z) := by
  simp only [cancelled,add_assoc]
  ring

theorem crossing_gain (w x y : ℝ) :
    w * |x| + w * |y| - w * |x+y| = 2 * w * cancelled x y := by
  unfold cancelled
  ring

/-- Comparisons of the sum of separate squares with the square of a joint prefix. -/
theorem many_bounds {ι : Type} (s : Finset ι) (x : ι → ℝ) :
    0 ≤ (∑ i ∈ s, x i)^2 ∧ (∑ i ∈ s, x i)^2 ≤ s.card * ∑ i ∈ s, (x i)^2 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq s (fun _ => (1:ℝ)) x
  exact ⟨sq_nonneg _, by simpa using h⟩

#print axioms assoc
#print axioms separated
#print axioms context
#print axioms equivalent
#print axioms pay_early
#print axioms split_square
#print axioms merge_abs
#print axioms merge_cases
#print axioms tree
#print axioms crossing_gain
#print axioms many_bounds
end GrandRH.SeamWords
