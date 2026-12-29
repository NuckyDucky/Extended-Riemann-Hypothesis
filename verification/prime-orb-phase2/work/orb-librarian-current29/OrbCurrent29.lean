import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Monoid.Unbundled.Pow
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Real.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Positivity

namespace PrimeOrb.Current29
open Finset
variable {ι S : Type*} [Fintype ι]

theorem fiber_card (U t : ι → ℕ) (signs : ι → Bool × Bool)
    (hinj : Function.Injective (fun i => (U i, t i, signs i))) (j r : ℕ) :
    (univ.filter (fun i => U i = j ∧ t i = r)).card ≤ 4 := by
  calc
    _ ≤ (univ : Finset (Bool × Bool)).card := by
      apply card_le_card_of_injOn signs (fun _ _ => mem_univ _)
      intro x hx y hy hxy
      obtain ⟨ux,tx⟩ := (mem_filter.mp hx).2
      obtain ⟨uy,ty⟩ := (mem_filter.mp hy).2
      apply hinj
      exact Prod.ext (ux.trans uy.symm) (Prod.ext (tx.trans ty.symm) hxy)
    _ = 4 := by rw [card_univ, Fintype.card_prod, Fintype.card_bool] <;> rfl

variable [AddCommMonoid S] [PartialOrder S] [IsOrderedAddMonoid S]

theorem current_sum (w : ℕ) (U t : ι → ℕ) (signs : ι → Bool × Bool)
    (R : ℕ → ℕ → S) (hinj : Function.Injective (fun i => (U i, t i, signs i)))
    (hu : ∀ i, U i ≤ w) (ht : ∀ i, t i ≤ min (U i) (w - U i))
    (hR : ∀ j r, 0 ≤ R j r) :
    (∑ i, R (U i - t i) (w - U i - t i)) ≤
      4 • ∑ j ∈ range (w+1), (R j (w-j) +
        ∑ r ∈ Icc 1 (min j (w-j)), R (j-r) (w-j-r)) := by
  classical
  let f := fun i => R (U i - t i) (w - U i - t i)
  have uMap : ∀ i ∈ (univ : Finset ι), U i ∈ range (w+1) :=
    fun i _ => mem_range.mpr (Nat.lt_succ_of_le (hu i))
  change (∑ i, f i) ≤ _
  rw [← sum_fiberwise_of_maps_to (g := U) uMap f, ← sum_nsmul]
  apply sum_le_sum
  intro j _
  let T := Icc 1 (min j (w-j))
  let J := univ.filter (fun i => U i = j)
  have tMap : ∀ i ∈ J, t i ∈ insert 0 T := by
    intro i hi
    have h := ht i
    rw [(mem_filter.mp hi).2] at h
    by_cases he : t i = 0
    · exact mem_insert.mpr (.inl he)
    · exact mem_insert.mpr (.inr (mem_Icc.mpr ⟨Nat.one_le_iff_ne_zero.mpr he,h⟩))
  calc
    _ = ∑ r ∈ insert 0 T, ∑ i ∈ J with t i = r, f i :=
      (sum_fiberwise_of_maps_to (g := t) tMap f).symm
    _ ≤ ∑ r ∈ insert 0 T, (4:ℕ) • R (j-r) (w-j-r) := by
      apply sum_le_sum
      intro r _
      have hc : (J.filter (fun i => t i = r)).card ≤ 4 := by
        simpa only [J,filter_filter] using fiber_card U t signs hinj j r
      refine (sum_le_card_nsmul _ _ (R (j-r) (w-j-r)) ?_).trans
        (nsmul_le_nsmul_left (hR _ _) hc)
      intro i hi
      obtain ⟨ij,it⟩ := mem_filter.mp hi
      simp only [f,(mem_filter.mp ij).2,it,le_refl]
    _ = _ := by
      rw [sum_nsmul, sum_insert (show 0 ∉ T by simp [T])]
      simp only [Nat.sub_zero,T]

#print axioms fiber_card
#print axioms current_sum
end PrimeOrb.Current29

namespace PrimeOrb.Current29
open Finset

/-- The last power is the exact unused amount, even for the empty prefix. -/
theorem dyadic_prefix (U m : ℕ) (hm : m ≤ U) :
    (∑ t ∈ Icc 1 m, (2:ℕ)^(U-t)) + 2^(U-m) = 2^U := by
  induction m with
  | zero => simp [Icc_eq_empty_of_lt (by decide : (0:ℕ) < 1)]
  | succ m ih =>
    have step : (2:ℕ)^(U-(m+1)) + 2^(U-(m+1)) = 2^(U-m) := by
      rw [← mul_two, ← pow_succ, show U-(m+1)+1 = U-m by omega]
    rw [sum_Icc_succ_top (by omega : 1 ≤ m+1), add_assoc, step]
    exact ih (by omega)

/-- The zero level alone contributes the entire initial amount. -/
theorem dyadic_zero (U m : ℕ) :
    (∑ t ∈ Icc 0 m, (2:ℕ)^(U-t)) = 2^U + ∑ t ∈ Icc 1 m, 2^(U-t) := by
  have e : Icc 0 m = insert 0 (Icc 1 m) := by
    ext t
    simp only [mem_Icc, mem_insert]
    omega
  rw [e, sum_insert (by simp), Nat.sub_zero]

theorem dyadic (U V : ℕ) :
    (∑ t ∈ Icc 1 (min U V), (2:ℕ)^(U-t)) + 2^(U-min U V) = 2^U :=
  dyadic_prefix U _ (min_le_left U V)

theorem dyadic_right_eq (U V : ℕ) :
    (∑ t ∈ Icc 1 (min U V), (2:ℕ)^(V-t)) + 2^(V-min U V) = 2^V :=
  dyadic_prefix V _ (min_le_right U V)

theorem dyadic_left_lt (U V : ℕ) :
    (∑ t ∈ Icc 1 (min U V), (2:ℕ)^(U-t)) < 2^U := by
  have := dyadic U V
  have hp : 0 < (2:ℕ)^(U-min U V) := by positivity
  omega

theorem dyadic_right_lt (U V : ℕ) :
    (∑ t ∈ Icc 1 (min U V), (2:ℕ)^(V-t)) < 2^V := by
  simpa only [min_comm V U] using dyadic_left_lt V U

theorem dyadic_left (U V : ℕ) :
    (∑ t ∈ Icc 1 (min U V), (2:ℕ)^(U-t)) ≤ 2^U :=
  (dyadic_left_lt U V).le

theorem dyadic_right (U V : ℕ) :
    (∑ t ∈ Icc 1 (min U V), (2:ℕ)^(V-t)) ≤ 2^V :=
  (dyadic_right_lt U V).le

theorem dyadic_pair_lt (U V : ℕ) :
    (∑ t ∈ Icc 1 (min U V), ((2:ℕ)^(U-t) + 2^(V-t))) < 2^U + 2^V := by
  rw [sum_add_distrib]
  exact add_lt_add (dyadic_left_lt U V) (dyadic_right_lt U V)

theorem dyadic_real (U V : ℕ) :
    (∑ t ∈ Icc 1 (min U V), (2:ℝ)^(U-t)) + 2^(U-min U V) = 2^U := by
  simpa only [Nat.cast_add, Nat.cast_sum, Nat.cast_pow, Nat.cast_ofNat] using
    congrArg (fun n : ℕ => (n:ℝ)) (dyadic U V)

theorem dyadic_real_right (U V : ℕ) :
    (∑ t ∈ Icc 1 (min U V), (2:ℝ)^(V-t)) + 2^(V-min U V) = 2^V := by
  simpa only [min_comm V U] using dyadic_real V U

theorem dyadic_real_left_lt (U V : ℕ) :
    (∑ t ∈ Icc 1 (min U V), (2:ℝ)^(U-t)) < 2^U := by
  exact lt_of_lt_of_eq (lt_add_of_pos_right _
    (by positivity : 0 < (2:ℝ)^(U-min U V))) (dyadic_real U V)

theorem dyadic_real_right_lt (U V : ℕ) :
    (∑ t ∈ Icc 1 (min U V), (2:ℝ)^(V-t)) < 2^V := by
  simpa only [min_comm V U] using dyadic_real_left_lt V U

theorem dyadic_pair_real_lt (U V : ℕ) :
    (∑ t ∈ Icc 1 (min U V), ((2:ℝ)^(U-t) + 2^(V-t))) < 2^U + 2^V := by
  rw [sum_add_distrib]
  exact add_lt_add (dyadic_real_left_lt U V) (dyadic_real_right_lt U V)

#print axioms dyadic_prefix
#print axioms dyadic_zero
#print axioms dyadic
#print axioms dyadic_right_eq
#print axioms dyadic_left_lt
#print axioms dyadic_right_lt
#print axioms dyadic_left
#print axioms dyadic_right
#print axioms dyadic_pair_lt
#print axioms dyadic_real
#print axioms dyadic_real_right
#print axioms dyadic_real_left_lt
#print axioms dyadic_real_right_lt
#print axioms dyadic_pair_real_lt
end PrimeOrb.Current29

/-! Exact current grouping for the four-site square.
Both sign tests take the nonnegative branch at zero. -/
namespace PrimeOrb.Current29

abbrev Site (w : ℕ) := Fin (w+1)
abbrev Grid (w : ℕ) := Site w × Site w

variable {w : ℕ}

def l (a : Site w) : ℤ := 2 * (a.val : ℤ) - w
def k (b : Site w) : ℤ := 2 * (b.val : ℤ) - w
def A (a b : Site w) : ℤ := (a.val : ℤ) - b.val
def B (a b : Site w) : ℤ := (a.val : ℤ) + b.val - w
def u (a b : Site w) := (A a b).natAbs
def v (a b : Site w) := (B a b).natAbs
def t (a b : Site w) := min (min a.val b.val) (min (w-a.val) (w-b.val))
def U (a b : Site w) := u a b + t a b
def V (a b : Site w) := v a b + t a b

def signs (p : Grid w) : Bool × Bool :=
  (decide (0 ≤ A p.1 p.2), decide (0 ≤ B p.1 p.2))

def key (p : Grid w) : ℕ × ℕ × Bool × Bool :=
  (U p.1 p.2,t p.1 p.2,signs p)

theorem div_left (a b : Site w) : A a b + B a b = l a := by
  unfold A B l
  omega

theorem div_right (a b : Site w) : B a b - A a b = k b := by
  unfold A B k
  omega

theorem width (a b : Site w) : U a b + V a b = w := by
  unfold U V u v t A B
  have ha := a.isLt
  have hb := b.isLt
  by_cases h : a.val ≤ b.val <;> by_cases g : a.val+b.val ≤ w <;> omega

theorem slack_eq (a b : Site w) : u a b + v a b + 2*t a b = w := by
  have h := width a b
  unfold U V at h
  omega

theorem parity (a b : Site w) : (u a b + v a b) % 2 = w % 2 := by
  have := slack_eq a b
  omega

theorem width_le (a b : Site w) : U a b ≤ w := by
  have := width a b
  omega

theorem slack_le (a b : Site w) : t a b ≤ min (U a b) (w-U a b) := by
  have hh := width a b
  unfold U at hh ⊢
  unfold V at hh
  omega

theorem first_load (a b : Site w) : U a b - t a b = u a b := Nat.add_sub_cancel _ _

theorem second_load (a b : Site w) : w-U a b-t a b = v a b := by
  have h : w-U a b = V a b := by have := width a b; omega
  rw [h]
  exact Nat.add_sub_cancel _ _

theorem signed_eq {x y : ℤ} (hab : x.natAbs = y.natAbs)
    (hs : decide (0 ≤ x) = decide (0 ≤ y)) : x = y := by
  by_cases hx : 0 ≤ x
  · have hy : 0 ≤ y := of_decide_eq_true (hs.symm.trans (decide_eq_true hx))
    omega
  · have hy : ¬ 0 ≤ y := of_decide_eq_false (hs.symm.trans (decide_eq_false hx))
    omega

theorem key_injective (w : ℕ) : Function.Injective (key (w := w)) := by
  rintro ⟨a,b⟩ ⟨c,d⟩ h
  simp only [key, signs, Prod.mk.injEq] at h
  obtain ⟨hu,ht,hA,hB⟩ := h
  have ha : A a b = A c d := by
    refine signed_eq ?_ hA
    change u a b = u c d
    rw [← first_load a b,← first_load c d,hu,ht]
  have hb : B a b = B c d := by
    refine signed_eq ?_ hB
    change v a b = v c d
    rw [← second_load a b,← second_load c d,hu,ht]
  unfold A at ha
  unfold B at hb
  have hac : a.val = c.val := by omega
  have hbd : b.val = d.val := by omega
  exact Prod.ext (Fin.ext hac) (Fin.ext hbd)

theorem multiplicity (w j r : ℕ) :
    (Finset.univ.filter (fun p : Grid w => U p.1 p.2 = j ∧ t p.1 p.2 = r)).card ≤ 4 :=
  fiber_card (fun p : Grid w => U p.1 p.2) (fun p => t p.1 p.2)
    signs (key_injective w) j r

theorem profile {S : Type*} [AddCommMonoid S] [PartialOrder S] [IsOrderedAddMonoid S]
    (w : ℕ) (R : ℕ → ℕ → S) (hR : ∀ j r, 0 ≤ R j r) :
    (∑ a : Site w, ∑ b : Site w, R (u a b) (v a b)) ≤
      4 • ∑ j ∈ Finset.range (w+1), (R j (w-j) +
        ∑ r ∈ Finset.Icc 1 (min j (w-j)), R (j-r) (w-j-r)) := by
  have e := current_sum w (fun p : Grid w => U p.1 p.2) (fun p => t p.1 p.2)
    signs R (key_injective w) (fun p => width_le _ _) (fun p => slack_le _ _) hR
  simpa only [Grid,Fintype.sum_prod_type,first_load,second_load] using e

theorem profile_nat (w : ℕ) (R : ℕ → ℕ → ℕ) :
    (∑ a : Site w, ∑ b : Site w, R (u a b) (v a b)) ≤
      4 * ∑ j ∈ Finset.range (w+1), (R j (w-j) +
        ∑ r ∈ Finset.Icc 1 (min j (w-j)), R (j-r) (w-j-r)) := by
  simpa only [nsmul_eq_mul, Nat.cast_ofNat] using profile w R (fun _ _ => Nat.zero_le _)

theorem profile_real (w : ℕ) (R : ℕ → ℕ → ℝ) (hR : ∀ j r, 0 ≤ R j r) :
    (∑ a : Site w, ∑ b : Site w, R (u a b) (v a b)) ≤
      4 * ∑ j ∈ Finset.range (w+1), (R j (w-j) +
        ∑ r ∈ Finset.Icc 1 (min j (w-j)), R (j-r) (w-j-r)) := by
  simpa only [nsmul_eq_mul, Nat.cast_ofNat] using profile w R hR

#print axioms div_left
#print axioms div_right
#print axioms width
#print axioms slack_eq
#print axioms parity
#print axioms width_le
#print axioms slack_le
#print axioms first_load
#print axioms second_load
#print axioms signed_eq
#print axioms key_injective
#print axioms multiplicity
#print axioms profile
#print axioms profile_nat
#print axioms profile_real
end PrimeOrb.Current29
