import PrimeOrbOddSlots29
import Mathlib.Data.Nat.Log

/-! Sharp logarithmic upper bound on the total absolute integer weight.
The proof charges a depth only when some node of that depth can reach L. -/
noncomputable section
namespace FieldTarget.OddRows
open Finset ArithmeticFunction
set_option maxHeartbeats 840000

def tree (L m h : ℕ) :=
  ∑ j ∈ range h, if 2^j*(L-1) < m then (2:ℕ)^j else 0

theorem tree_rec {L m : ℕ} (hm : L ≤ m) (hL : 2 ≤ L) (h : ℕ) :
    tree L m (h+1) = 1 + 2 * tree L (half m) h := by
  rw [tree, sum_range_succ', tree, Finset.mul_sum, add_comm]
  congr 1
  · simp [show L-1 < m by omega]
  · refine sum_congr rfl fun j _ => ?_
    rw [pow_succ', mul_assoc]
    unfold half
    split_ifs <;> first | omega | ring

theorem tree_mono {a b : ℕ} (h : a ≤ b) (L m : ℕ) :
    tree L a m ≤ tree L b m := by
  unfold tree
  refine sum_le_sum fun j _ => ?_
  split_ifs <;> first | exact Nat.zero_le _ | omega

theorem recover_bound {L : ℕ} (hL : 2 ≤ L) (e : ℕ → ℤ) (he : ∀ n, |e n| ≤ 1)
    (m h : ℕ) (hb : m ≤ 2^h * (L-1)) :
    |recover L e m| ≤ (tree L m h : ℤ) := by
  induction h generalizing m with
  | zero =>
    rw [pow_zero,one_mul] at hb
    rw [recover,ite_eq_right (by omega : ¬(L ≤ m ∧ 2 ≤ m)),abs_zero]
    positivity
  | succ h ih =>
    rw [recover]
    split_ifs with hm
    · rw [pow_succ', mul_assoc] at hb
      have ht := ih (half m) (by unfold half; omega)
      have hz := ih (m/2) (by omega)
      have hh : (tree L (m/2) h : ℤ) ≤ tree L (half m) h := by
        exact_mod_cast tree_mono (show m/2 ≤ half m by unfold half; omega) L h
      rw [tree_rec hm.1 hL h, Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat]
      refine (abs_add_le _ _).trans ((add_le_add
        ((abs_add_le _ _).trans (add_le_add (he _) ht)) hz).trans ?_)
      linarith
    · rw [abs_zero]
      positivity

def quota (R u h : ℕ) :=
  (if u ≤ R then 1 else 0) +
    ∑ j ∈ range h, if u ≤ R/2^(j+1) then (2:ℕ)^j else 0

theorem quota_bound {L U : ℕ} (hL : 2 ≤ L)
    (e : ℕ → ℤ) (he : ∀ n, |e n| ≤ 1) {u : ℕ} (hu : 0 < u) :
    |oddRead L e (U/u)| ≤ (quota (radius L U) u (Nat.log 2 (radius L U)) : ℤ) := by
  let R := radius L U
  let h := Nat.log 2 R
  have cut (k : ℕ) (hk : k*(L-1) < U/u) : k*u ≤ R := by
    unfold R radius
    rw [Nat.le_div_iff_mul_le (by omega : 0 < L-1)]
    have ht := Nat.mul_le_mul_right u (show k*(L-1)+1 ≤ U/u by omega)
    have hh := Nat.div_mul_le_self U u
    rw [mul_right_comm k u (L-1)]
    change (k*(L-1)+1)*u ≤ _ at ht
    rw [Nat.add_mul,one_mul] at ht
    omega
  have enough (j : ℕ) (hj : 2^j * (L-1) < half (U/u)) : u ≤ R/2^(j+1) := by
    rw [Nat.le_div_iff_mul_le (by positivity),mul_comm]
    refine cut _ ?_
    rw [pow_succ',mul_assoc]
    unfold half at hj
    omega
  have height : half (U/u) ≤ 2^h*(L-1) := by
    by_contra! hh
    have hl := enough h hh
    have hz : R/2^(h+1) = 0 :=
      Nat.div_eq_of_lt (Nat.lt_pow_succ_log_self (by decide : 1 < 2) R)
    omega
  rw [oddRead]
  split_ifs with hm
  · have hs : u ≤ R := by simpa using cut 1 (by rw [one_mul]; omega)
    have hk : 1 + tree L (half (U/u)) h ≤ quota R u h := by
      rw [quota,ite_eq_left hs,tree]
      refine Nat.add_le_add le_rfl (sum_le_sum ?_)
      intro j _
      by_cases hj : 2^j * (L-1) < half (U/u)
      · rw [ite_eq_left hj,ite_eq_left (enough j hj)]
      · rw [ite_eq_right hj]; exact Nat.zero_le _
    refine (abs_add_le _ _).trans ((add_le_add (he _)
      (recover_bound hL e he _ h height)).trans ?_)
    exact_mod_cast hk
  · rw [abs_zero]
    positivity

private theorem trunc {U M : ℕ} (h : M ≤ U) (v : ℕ) :
    (∑ u ∈ Ioc 0 U, if u ≤ M then v else 0) = M * v := by
  have e : (Ioc 0 U).filter (fun u => u ≤ M) = Ioc 0 M := by
    ext u
    simp only [mem_filter,mem_Ioc]
    omega
  rw [← sum_filter,e,sum_const]
  simp

theorem total_quota {R U : ℕ} (hr : R ≤ U) (h : ℕ) :
    ∑ u ∈ Ioc 0 U, quota R u h ≤ R + h*(R/2) := by
  unfold quota
  rw [sum_add_distrib,trunc hr,mul_one,sum_comm]
  refine Nat.add_le_add le_rfl ?_
  calc
    _ ≤ ∑ _j ∈ range h, R/2 := by
      refine sum_le_sum fun j _ => ?_
      rw [trunc ((Nat.div_le_self R _).trans hr),
        Nat.le_div_iff_mul_le (by decide : 0 < 2), mul_assoc, ← pow_succ]
      exact Nat.div_mul_le_self _ _
    _ = _ := by simp

theorem noise (L U : ℕ) (hL : 2 ≤ L) :
    (∑ n ∈ slots L U, |weights L U n|) ≤
      ((radius L U + (Nat.log 2 (radius L U))*(radius L U/2) : ℕ) : ℤ) := by
  let e := fun n => if weights L U n < 0 then (-1:ℤ) else 1
  have he (n : ℕ) : |e n| ≤ 1 := by unfold e; split <;> norm_num
  have eq : (∑ n ∈ slots L U, |weights L U n|) = inverse L U e := by
    rw [← weighted hL]
    refine sum_congr rfl fun n _ => ?_
    simp only [e,zsmul_eq_mul,Int.cast_id]
    split
    next h => rw [abs_of_neg h,mul_neg_one]
    next h => rw [abs_of_nonneg (not_lt.mp h),mul_one]
  have hr : radius L U ≤ U := (Nat.div_le_self (U-1) _).trans (by omega)
  rw [eq,inverse]
  refine (le_abs_self _).trans ((abs_sum_le_sum_abs _ _).trans ?_)
  refine le_trans ?_ (show ((∑ u ∈ Ioc 0 U, quota (radius L U) u
      (Nat.log 2 (radius L U)) : ℕ) : ℤ) ≤ _ by exact_mod_cast total_quota hr _)
  rw [Nat.cast_sum]
  refine sum_le_sum fun u hu => ?_
  split
  · rw [zsmul_eq_mul,abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) abs_moebius_le_one).trans
      (quota_bound hL e he (mem_Ioc.mp hu).1)
  · rw [abs_zero]; positivity

end FieldTarget.OddRows
end
#print axioms FieldTarget.OddRows.recover_bound
#print axioms FieldTarget.OddRows.quota_bound
#print axioms FieldTarget.OddRows.total_quota
#print axioms FieldTarget.OddRows.noise
