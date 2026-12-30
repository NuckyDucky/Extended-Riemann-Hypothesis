import PrimeOrbBox29

/-!
# Pigeonhole with one alphabet size per coordinate

Adapt the interval argument of PrimeOrb.Box.box. The input alphabet
has cardinality N^(a i), while the k-th output has at most N^(r k)
possibilities. The exponents need not be equal.
-/
noncomputable section
namespace PrimeOrb.Unequal
open Finset
set_option maxHeartbeats 1700000

variable {I K : Type} [Fintype I] [Fintype K] {N b h m p q : ℕ}

theorem alphabets (W : K → I → ℤ) (a : I → ℕ) (r : K → ℕ)
    (hn : 1 < N) (size : ∀ k, ∑ i, (N:ℤ)^(a i) * |W k i| ≤ (N:ℤ)^(r k))
    (room : ∑ k, r k < ∑ i, a i) :
    ∃ z : I → ℤ, (∀ i, |z i| ≤ (N:ℤ)^(a i)) ∧
      (∀ k, ∑ i, z i * W k i = 0) ∧ ∃ i, z i ≠ 0 := by
  classical
  let X := ∀ i, Fin (N^(a i))
  let val (x : X) (k : K) := ∑ i, ((x i).val : ℤ) * W k i
  let low (k : K) := ∑ i, ((N:ℤ)^(a i) - 1) * min (W k i) 0
  have limit (x : X) (i) : ((x i).val:ℤ) < (N:ℤ)^(a i) := by
    exact_mod_cast (x i).isLt
  have bound (x : X) (k : K) : 0 ≤ val x k - low k ∧ val x k - low k < (N:ℤ)^(r k) := by
    unfold val low
    rw [← sum_sub_distrib]
    have point (i : I) :
        0 ≤ ((x i).val : ℤ)*W k i - ((N:ℤ)^(a i)-1)*min (W k i) 0 ∧
        ((x i).val : ℤ)*W k i - ((N:ℤ)^(a i)-1)*min (W k i) 0 + |W k i| ≤
          (N:ℤ)^(a i)*|W k i| := by
      have hi := limit x i
      have lo : 0 ≤ ((x i).val : ℤ) := by positivity
      rcases le_total 0 (W k i) with e|e
      · rw [min_eq_right e,abs_of_nonneg e,mul_zero,sub_zero]
        exact ⟨mul_nonneg lo e,by
          rw [← add_one_mul]
          exact mul_le_mul_of_nonneg_right (by omega) e⟩
      · rw [min_eq_left e,abs_of_nonpos e]
        constructor
        · exact sub_nonneg.mpr (mul_le_mul_of_nonpos_right (by omega) e)
        · linarith only [mul_nonpos_of_nonneg_of_nonpos lo e]
    refine ⟨sum_nonneg fun i _ => (point i).1,?_⟩
    by_cases ne : ∃ i, W k i ≠ 0
    · obtain ⟨j,hj⟩ := ne
      refine lt_of_lt_of_le ?_ (size k)
      exact sum_lt_sum (fun i _ => le_trans (le_add_of_nonneg_right (abs_nonneg _)) (point i).2)
        ⟨j,mem_univ _,lt_of_lt_of_le (lt_add_of_pos_right _ (abs_pos.mpr hj)) (point j).2⟩
    · push Not at ne
      simp only [ne,mul_zero,min_self,sub_self,sum_const_zero]
      positivity
  let code (x : X) (k : K) : Fin (N^(r k)) :=
    ⟨(val x k-low k).toNat,by
      have e := (bound x k).2
      have eq := Int.toNat_of_nonneg (bound x k).1
      rw [← eq] at e
      exact_mod_cast e⟩
  have small : Fintype.card (∀ k, Fin (N^(r k))) < Fintype.card X := by
    simp only [X,Fintype.card_pi,Fintype.card_fin,prod_pow_eq_pow_sum]
    exact Nat.pow_lt_pow_right hn room
  obtain ⟨x,y,ne,e⟩ := Fintype.exists_ne_map_eq_of_card_lt code small
  refine ⟨fun i => ((x i).val : ℤ) - (y i).val,?_,?_,?_⟩
  · intro i
    have := limit x i
    have := limit y i
    dsimp only
    rw [abs_le]
    constructor <;> omega
  · intro k
    have h := congrArg (fun z : Fin (N^(r k)) => (z.val:ℤ)) (congrFun e k)
    dsimp only [code] at h
    rw [Int.toNat_of_nonneg (bound x k).1,Int.toNat_of_nonneg (bound y k).1] at h
    simp only [sub_mul,sum_sub_distrib]
    exact sub_eq_zero.mpr (show val x k = val y k by omega)
  · by_contra! h
    exact ne (funext fun i => Fin.ext (by have := h i; omega))

def Standard (N m b h p q : ℕ) : Prop :=
  (h+b+5)*(q+p*m*(m+1)+m*m) ≤ h*(2*N*m)

def Weighted (N m b h p q : ℕ) : Prop :=
  2*(h+b+4)*q + (2*h+b+5)*p*m*(m+1)+2*h*m*m < 2*(2*h+b+1)*N*m

theorem same_height (hm : 0 < m) (hn : 0 < N) (old : Standard N m b h p q) :
    Weighted N m b h p q := by
  unfold Standard at old
  unfold Weighted
  linarith only [old,Nat.mul_pos hn hm,Nat.zero_le q,Nat.zero_le (p*m*(m+1)),
    Nat.zero_le (b*p*m*(m+1)),Nat.zero_le (m*m),Nat.zero_le (b*m*m),Nat.zero_le (b*N*m)]

theorem threshold (hm : 0 < m) (first : (b+2)*(p*m+m) ≤ b*N)
    (new : Weighted N m b h p q) : Standard N m b ((b+5)*(h+b+4)) p q := by
  have light : p*m+m ≤ N := by
    apply le_of_mul_le_mul_left _ (show 0 < b+2 by omega)
    exact first.trans (Nat.mul_le_mul_right N (by omega))
  have edges : p*m*(m+1)+2*m*m ≤ 2*N*m := by
    linarith only [Nat.mul_le_mul_left (p*m) (show m+1 ≤ 2*m by omega),
      Nat.mul_le_mul_right m light]
  unfold Weighted at new
  have room : (h+b+4)*(q+p*m*(m+1)+m*m) + 3*N*m ≤ (h+b+4)*(2*N*m) := by
    linarith only [new,Nat.mul_le_mul_left (b+4) edges,Nat.zero_le (p*m*(m+1))]
  have fit : q+p*m*(m+1)+m*m ≤ 2*N*m := by
    apply le_of_mul_le_mul_left _ (show 0 < h+b+4 by omega)
    exact (Nat.le_add_right _ _).trans room
  unfold Standard
  linarith only [Nat.mul_le_mul_left (b+5) room,Nat.mul_le_mul_left (b+5) fit,
    Nat.zero_le ((b+5)*N*m)]

end PrimeOrb.Unequal
end
#print axioms PrimeOrb.Unequal.alphabets
#print axioms PrimeOrb.Unequal.same_height
#print axioms PrimeOrb.Unequal.threshold
