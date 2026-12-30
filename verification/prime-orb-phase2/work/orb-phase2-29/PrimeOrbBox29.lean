import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Tactic

/-!
# Integer masks with prescribed coordinate costs

Each reading runs through an integer interval of length at most the
mask height times the absolute row sum. Subtract its own lower endpoint.
This retains the height-one case and the equality case in the rate bound.
Compare the earlier CylinderCut.kernel in the cylinder-crossing project.
-/
namespace PrimeOrb.Box
open Finset
variable {I K : Type} [Fintype I] [Fintype K]

def SmallKernel (W : K → I → ℤ) (H : ℕ) : Prop :=
  ∃ f : I → ℤ, (∀ i, |f i| ≤ (H : ℤ)) ∧
    (∀ k, ∑ i, f i * W k i = 0) ∧ ∃ i, f i ≠ 0

/-- The bound can vary from one equation to another. -/
theorem box (W : K → I → ℤ) (H : ℕ) (A : K → ℕ)
    (hA : ∀ k, ∑ i, |W k i| ≤ (A k : ℤ))
    (count : (∏ k, (H*A k+1)) < (H+1)^Fintype.card I) : SmallKernel W H := by
  classical
  let X := I → Fin (H+1)
  let val (x : X) (k : K) := ∑ i, ((x i).val : ℤ) * W k i
  let low (k : K) := ∑ i, (H : ℤ) * min (W k i) 0
  have bounds (x : X) (k : K) :
      0 ≤ val x k - low k ∧ val x k - low k ≤ (H : ℤ) * (A k : ℤ) := by
    unfold val low
    rw [← sum_sub_distrib]
    have term (i : I) :
        0 ≤ ((x i).val : ℤ)*W k i - (H : ℤ)*min (W k i) 0 ∧
        ((x i).val : ℤ)*W k i - (H : ℤ)*min (W k i) 0 ≤ (H : ℤ)*|W k i| := by
      have hi : ((x i).val : ℤ) ≤ H := by exact_mod_cast Nat.le_of_lt_succ (x i).isLt
      have hi' : 0 ≤ ((x i).val : ℤ) := Int.natCast_nonneg _
      rcases le_total 0 (W k i) with h | h
      · rw [min_eq_right h, abs_of_nonneg h, mul_zero, sub_zero]
        exact ⟨mul_nonneg hi' h, mul_le_mul_of_nonneg_right hi h⟩
      · rw [min_eq_left h, abs_of_nonpos h, mul_neg]
        exact ⟨sub_nonneg.mpr (mul_le_mul_of_nonpos_right hi h),
          by have := mul_nonpos_of_nonneg_of_nonpos hi' h; omega⟩
    refine ⟨sum_nonneg (fun i _ => (term i).1), ?_⟩
    refine (sum_le_sum (fun i _ => (term i).2)).trans ?_
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (hA k) (Int.natCast_nonneg _)
  let code (x : X) (k : K) : Fin (H*A k+1) :=
    ⟨(val x k - low k).toNat, by
      have hb := (bounds x k).2
      have hz := Int.toNat_of_nonneg (bounds x k).1
      rw [← hz] at hb
      exact Nat.lt_succ_of_le (by exact_mod_cast hb)⟩
  have size : Fintype.card ((k : K) → Fin (H*A k+1)) < Fintype.card X := by
    simp only [X,Fintype.card_pi,Fintype.card_fin]
    simpa using count
  obtain ⟨x,y,ne,e⟩ := Fintype.exists_ne_map_eq_of_card_lt code size
  refine ⟨fun i => ((x i).val : ℤ) - (y i).val, fun i => ?_, fun k => ?_, ?_⟩
  · have hx := (x i).isLt
    have hy := (y i).isLt
    dsimp only
    rw [abs_le]
    constructor <;> omega
  · have eq := congrArg (fun z : Fin (H*A k+1) => (z.val : ℤ)) (congrFun e k)
    dsimp only [code] at eq
    rw [Int.toNat_of_nonneg (bounds x k).1, Int.toNat_of_nonneg (bounds y k).1] at eq
    simp only [sub_mul,sum_sub_distrib]
    exact sub_eq_zero.mpr (show val x k = val y k by omega)
  · by_contra! h
    exact ne (funext fun i => Fin.ext (by have := h i; omega))

/-- The extra endpoint in the mask alphabet permits equality in the budget. -/
theorem bit_count {p b H m q : ℕ} (hp : 0 < p) (hm : 0 < m)
    (hb : 0 < b) (bits : 2^b ≤ H+1) (room : (b+p)*q ≤ b*m) :
    (H*2^p+1)^q < (H+1)^m := by
  have h1 : 1 < H+1 := lt_of_lt_of_le (Nat.one_lt_two_pow hb.ne') bits
  by_cases hq : q = 0
  · rw [hq,pow_zero]
    exact one_lt_pow₀ h1 hm.ne'
  have le : q ≤ m := by
    apply le_of_mul_le_mul_left _ hb
    exact (Nat.mul_le_mul_right q (Nat.le_add_right b p)).trans room
  have pq : p*q ≤ b*(m-q) := by
    rw [Nat.mul_sub]
    rw [add_mul] at room
    omega
  calc
    _ < ((H+1)*2^p)^q := by
      apply Nat.pow_lt_pow_left _ hq
      rw [add_mul,one_mul]
      have := Nat.one_lt_two_pow hp.ne'
      omega
    _ = (H+1)^q * 2^(p*q) := by rw [mul_pow,pow_mul]
    _ ≤ (H+1)^q * (H+1)^(m-q) := by
      apply Nat.mul_le_mul_left
      refine (Nat.pow_le_pow_right (by decide : 0 < 2) pq).trans ?_
      rw [pow_mul]
      exact Nat.pow_le_pow_left bits _
    _ = _ := by rw [← pow_add,Nat.add_sub_of_le le]

theorem kernel (W : K → I → ℤ) {H p b : ℕ} (hp : 0 < p) (hi : 0 < Fintype.card I)
    (hb : 0 < b) (bits : 2^b ≤ H+1)
    (cost : ∀ k, ∑ i, |W k i| ≤ (2:ℤ)^p)
    (room : (b+p)*Fintype.card K ≤ b*Fintype.card I) : SmallKernel W H := by
  apply box W H (fun _ => 2^p)
  · intro k
    simpa only [Nat.cast_pow,Nat.cast_ofNat] using cost k
  · rw [prod_const,card_univ]
    exact bit_count hp hi hb bits room

end PrimeOrb.Box
#print axioms PrimeOrb.Box.box
#print axioms PrimeOrb.Box.bit_count
#print axioms PrimeOrb.Box.kernel
