import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

/-!
# A four-degree equality test

If two complementary matrix views achieve their reciprocal degree
bounds inside a balanced four-site support, each of the four local
multiplicities is exactly the square root of the alphabet size.
All estimates use rational arithmetic.
-/
namespace PrimeOrb.Balance
open Finset
set_option maxHeartbeats 1000000

private theorem pair {n x y : ℚ} (hx : 0 < x) (prod : x*y = (n^2)^2) :
    2*n^2 ≤ x+y ∧ (x+y = 2*n^2 → x = n^2) := by
  have id : x*(x+y-2*n^2) = (x-n^2)^2 := by
    linear_combination prod
  constructor
  · have : 0 ≤ x*(x+y-2*n^2) := id.symm ▸ sq_nonneg _
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_right this hx)
  · intro h
    rw [h,sub_self,mul_zero] at id
    nlinarith only [id]

theorem four {n x y z t : ℚ} (hn : 0 < n) (hx : 0 < x) (hy : 0 < y)
    (hz : 0 < z) (ht : 0 < t) (p : x*y*(z*t) = (n^2)^2) :
    4*n ≤ x+y+z+t ∧ (x+y+z+t = 4*n → x = n ∧ y = n ∧ z = n ∧ t = n) := by
  have a := pair (mul_pos hx hy) p
  have b := pair (mul_pos hx hz) (show x*z*(y*t) = (n^2)^2 by rw [← p]; ring)
  have c := pair (mul_pos hx ht) (show x*t*(y*z) = (n^2)^2 by rw [← p]; ring)
  have id : (x+y+z+t)^2-(4*n)^2 =
      (x-y)^2 + (z-t)^2 + 4*(x*y+z*t-2*n^2) +
      2*(x*z+y*t-2*n^2) + 2*(x*t+y*z-2*n^2) := by ring
  constructor
  · have e : (4*n)^2 ≤ (x+y+z+t)^2 := by
      linarith only [id,a.1,b.1,c.1,sq_nonneg (x-y),sq_nonneg (z-t)]
    nlinarith only [e,hn,hx,hy,hz,ht]
  · intro h
    have e : (x+y+z+t)^2-(4*n)^2 = 0 := by rw [h,sub_self]
    have e₁ : x*y+z*t = 2*n^2 := by
      linarith only [id,e,a.1,b.1,c.1,sq_nonneg (x-y),sq_nonneg (z-t)]
    have e₂ : (x-y)^2+(z-t)^2 = 0 := by
      linarith only [id,e,a.1,b.1,c.1,sq_nonneg (x-y),sq_nonneg (z-t)]
    have hxy : x = y := by nlinarith only [e₂,sq_nonneg (z-t)]
    have hzt : z = t := by nlinarith only [e₂,sq_nonneg (x-y)]
    have hxn : x = n := by nlinarith only [a.2 e₁,hxy,hx,hn]
    exact ⟨hxn,hxy.symm.trans hxn,by linarith,by linarith⟩

variable {I : Type} [Fintype I] {n : ℚ}

/-- The harmonic degree budgets and the two corner counts exhaust the
arithmetic mean. Equality therefore holds on every edge. -/
theorem force (hn : 0 < n) (card : (Fintype.card I : ℚ) = n^2)
    (a b c d : I → ℚ) (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i)
    (hc : ∀ i, 0 < c i) (hd : ∀ i, 0 < d i)
    (ab : ∑ i, 1/(a i*b i) ≤ n) (cd : ∑ i, 1/(c i*d i) ≤ n)
    (ac : ∑ i, a i*c i ≤ n^3) (bd : ∑ i, b i*d i ≤ n^3) :
    ∀ i, a i*c i = n ∧ b i*d i = n ∧ a i*b i = n ∧ c i*d i = n := by
  let x := fun i => n^2*(1/(a i*b i))
  let y := fun i => n^2*(1/(c i*d i))
  let z := fun i => a i*c i
  let t := fun i => b i*d i
  have h (i : I) := four hn
    (show 0 < x i by unfold x; exact mul_pos (by positivity) (one_div_pos.mpr (mul_pos (ha i) (hb i))))
    (show 0 < y i by unfold y; exact mul_pos (by positivity) (one_div_pos.mpr (mul_pos (hc i) (hd i))))
    (mul_pos (ha i) (hc i)) (mul_pos (hb i) (hd i))
    (by
      have h₁ := (ha i).ne'
      have h₂ := (hb i).ne'
      have h₃ := (hc i).ne'
      have h₄ := (hd i).ne'
      unfold x y
      field_simp)
  have sx : ∑ i, x i ≤ n^3 := by
    unfold x
    rw [← mul_sum,pow_succ n 2]
    exact mul_le_mul_of_nonneg_left ab (sq_nonneg _)
  have sy : ∑ i, y i ≤ n^3 := by
    unfold y
    rw [← mul_sum,pow_succ n 2]
    exact mul_le_mul_of_nonneg_left cd (sq_nonneg _)
  have top : ∑ i, (x i+y i+z i+t i) ≤ ∑ _i : I, 4*n := by
    simp only [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,card]
    unfold z t
    linarith only [sx,sy,ac,bd]
  have lo (i : I) (_ : i ∈ univ) : 4*n ≤ x i+y i+z i+t i := (h i).1
  have all := (sum_eq_sum_iff_of_le lo).mp ((sum_le_sum lo).antisymm top)
  intro i
  obtain ⟨hx,hy,hz,ht⟩ := (h i).2 (all i (mem_univ _)).symm
  have inv (s : ℚ) (hs : 0 < s) (e : n^2*(1/s) = n) : s = n := by
    rw [← mul_div_assoc, mul_one, div_eq_iff hs.ne'] at e
    exact mul_left_cancel₀ hn.ne' (by rw [← e,sq])
  exact ⟨hz,ht,inv _ (mul_pos (ha i) (hb i)) hx,inv _ (mul_pos (hc i) (hd i)) hy⟩

theorem rigid (hn : 0 < n) (card : (Fintype.card I : ℚ) = n^2)
    (a b c d : I → ℚ) (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i)
    (hc : ∀ i, 0 < c i) (hd : ∀ i, 0 < d i)
    (ab : ∑ i, 1/(a i*b i) ≤ n) (cd : ∑ i, 1/(c i*d i) ≤ n)
    (ac : ∑ i, a i*c i ≤ n^3) (bd : ∑ i, b i*d i ≤ n^3)
    (ad : ∑ i, a i*d i ≤ n^3) (bc : ∑ i, b i*c i ≤ n^3) :
    ∀ i, (a i)^2 = n := by
  have h := force hn card a b c d ha hb hc hd ab cd ac bd
  have g := force hn card a b d c ha hb hd hc ab (by simpa only [mul_comm] using cd) ad bc
  intro i
  have eq : a i = d i := mul_right_cancel₀ (hc i).ne'
    ((h i).1.trans ((h i).2.2.2.symm.trans (mul_comm ..)))
  rw [sq,← (g i).1,eq]
end PrimeOrb.Balance

#print axioms PrimeOrb.Balance.four
#print axioms PrimeOrb.Balance.force
#print axioms PrimeOrb.Balance.rigid
