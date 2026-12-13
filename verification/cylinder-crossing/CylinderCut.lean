import CylinderRelation

/-!
# How much space a cylinder table must use in each direction

Contract a single pair of letters against every upper matrix entry.
A bounded collision of those integer vectors annihilates every table,
and one lower input recovers a nonzero crossed entry. Reflection gives
the other estimate on the same list of offers.
-/
noncomputable section
open Finset Filter
open OAI.NumberTheory.Transcendence.Tensor.Diagonal.Crossing
open scoped Classical

namespace FieldTarget.CylinderTest
open AxisTables


variable {w r : ℕ}

/-- Bounded integer pigeonhole. With up to N² free entries in [0,N⁶), a reading
with coefficients of magnitude ≤ N lies in [-N⁹,N⁹]. For N ≥ 2 there are
at most N¹¹ possible outcomes per reading. -/
theorem kernel {I K : Type} [Fintype I] [Fintype K] [Nonempty I]
    (hw : 0 < w) (hi : Fintype.card I ≤ 2^(2*w))
    (W : K → I → ℤ) (hW : ∀ k i, |W k i| ≤ 2^w)
    (hk : 2 * Fintype.card K ≤ Fintype.card I) :
    ∃ f : I → ℤ, (∀ i, |f i| ≤ 2^(6*w)) ∧
      (∀ k, ∑ i, f i * W k i = 0) ∧ ∃ i, f i ≠ 0 := by
  let X := I → Fin (2^(6*w))
  let total (x : X) (k : K) := ∑ i, (↑(x i).val : ℤ) * W k i
  have bound (x : X) (k : K) : |total x k| ≤ (2:ℤ)^(9*w) := by
    apply (abs_sum_le_sum_abs ..).trans
    calc
      _ ≤ ∑ _i : I, (2:ℤ)^(6*w) * 2^w := by
        apply sum_le_sum
        intro i _
        rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg _)]
        have h : (↑(x i).val : ℤ) ≤ 2^(6*w) := by exact_mod_cast (x i).isLt.le
        exact mul_le_mul h (hW k i) (abs_nonneg _) (by positivity)
      _ ≤ (↑(2^(2*w) : ℕ) : ℤ) * ((2:ℤ)^(6*w) * 2^w) := by
        rw [sum_const,card_univ,nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hi) (by positivity)
      _ = (2:ℤ)^(9*w) := by
        push_cast
        rw [← pow_add, ← pow_add]
        congr 1
        omega
  have pos (x : X) (k : K) : 0 ≤ total x k + 2^(9*w) := by
    have := (abs_le.mp (bound x k)).1
    omega
  have range (x : X) (k : K) : (total x k + 2^(9*w)).toNat < 2^(11*w) := by
    have lim : (2:ℤ)^(9*w+1) < 2^(11*w) :=
      pow_lt_pow_right₀ (by norm_num) (by omega)
    rw [pow_succ] at lim
    have h := (abs_le.mp (bound x k)).2
    have z : total x k + 2^(9*w) < (2:ℤ)^(11*w) := by omega
    have he := Int.toNat_of_nonneg (pos x k)
    rw [← he] at z
    exact_mod_cast z
  let encode (x : X) (k : K) : Fin (2^(11*w)) := ⟨_, range x k⟩
  have size : Fintype.card (K → Fin (2^(11*w))) < Fintype.card X := by
    simp only [X, Fintype.card_fun, Fintype.card_fin, ← pow_mul]
    apply pow_lt_pow_right₀ (by decide : (1:ℕ) < 2)
    have hip : 0 < Fintype.card I := Fintype.card_pos
    have aux : 11 * Fintype.card K < 6 * Fintype.card I := by omega
    simpa only [mul_left_comm, mul_assoc, mul_comm] using Nat.mul_lt_mul_of_pos_left aux hw
  obtain ⟨x,y,ne,e⟩ := Fintype.exists_ne_map_eq_of_card_lt encode size
  refine ⟨fun i => (↑(x i).val : ℤ) - ↑(y i).val,fun i => ?_,fun k => ?_,?_⟩
  · have hx : (↑(x i).val : ℤ) < 2^(6*w) := by exact_mod_cast (x i).isLt
    have hy : (↑(y i).val : ℤ) < 2^(6*w) := by exact_mod_cast (y i).isLt
    change |(↑(x i).val : ℤ) - ↑(y i).val| ≤ 2^(6*w)
    rw [abs_le]
    constructor <;> omega
  · have he : total x k = total y k := by
      have eq := congrArg (fun u : Fin (2^(11*w)) => (↑u.val : ℤ)) (congrFun e k)
      dsimp only [encode] at eq
      rw [Int.toNat_of_nonneg (pos x k), Int.toNat_of_nonneg (pos y k)] at eq
      exact add_right_cancel eq
    simp only [sub_mul, sum_sub_distrib]
    exact sub_eq_zero.mpr he
  · by_contra! bad
    exact ne (funext fun i => Fin.ext (by have := bad i; omega))

def capacity (t : Fin r → Term w) : ℕ := ∑ j, 2^(2*(t j).v)

/-- One cut of a list. Its internal ports index all the upper matrix entries. -/
theorem one_cut (hw : 0 < w) (t : Fin r → Term w) (ht : ∀ j, Binary (t j))
    (low : 2 * capacity t ≤ 2^(2*w)) : Separates 6 t := by
  let K := (j : Fin r) × Pair (t j).v
  let W (k : K) (x : Pair w) := CylinderShop.top (t k.1) x.1 x.2 k.2.1 k.2.2
  have hk : 2 * Fintype.card K ≤ Fintype.card (Pair w) := by
    rw [card_pair, Fintype.card_sigma]
    simpa only [capacity,card_pair] using low
  obtain ⟨f,hf,ker,q,hq⟩ := kernel hw (card_pair w).le W
    (fun k x => CylinderShop.small_top (ht k.1) x.1 x.2 _ _) hk
  let g (x : Quad w) := if x.2 = q then f x.1 else 0
  refine ⟨g,fun x => ?_,fun j => ?_,?_⟩
  · dsimp only [g]
    split
    · exact hf x.1
    · simp
  · rw [Fintype.sum_prod_type]
    simp only [g, ite_mul, zero_mul, sum_ite_eq', mem_univ, ite_true]
    simp only [read,CylinderShop.trace_split, mul_sum]
    rw [sum_comm]
    apply sum_eq_zero
    intro k _
    simp_rw [← mul_assoc]
    rw [← sum_mul]
    change (∑ i, f i * W ⟨j,k⟩ i) * _ = 0
    rw [ker,zero_mul]
  · rw [Fintype.sum_prod_type]
    simpa only [g, ite_mul, zero_mul, sum_ite_eq', mem_univ, ite_true, target,
      ← Prod.ext_iff, mul_ite, mul_one, mul_zero, sum_ite_eq] using hq

def reflect (x : Quad w) : Quad w := ((x.1.1,x.2.2),(x.2.1,x.1.2))

theorem reflect_involution : Function.Involutive (reflect (w := w)) := fun _ => rfl

theorem reverse_cut (t : Fin r → Term w) {C : ℕ}
    (h : Separates C (fun j => CylinderShop.flip (t j))) : Separates C t := by
  obtain ⟨f,hf,hz,hn⟩ := h
  let e : Quad w ≃ Quad w := (reflect_involution (w := w)).toPerm
  refine ⟨fun x => f (reflect x),fun x => hf _,fun j => ?_,?_⟩
  · rw [← e.sum_comp (fun x => f (reflect x) * read (t j) x)]
    refine Eq.trans (sum_congr rfl (fun x _ => ?_)) (hz j)
    change f x * (t j).contract x.1.1 x.2.2 x.2.1 x.1.2 =
      f x * (CylinderShop.flip (t j)).contract x.1.1 x.1.2 x.2.1 x.2.2
    rw [CylinderShop.flip_eq (t j) x.1.1 x.2.2 x.2.1 x.1.2]
  · rw [← e.sum_comp (fun x => f (reflect x) * target x)]
    have fixed (x : Quad w) : target (e x) = target x := by
      change target (reflect x) = target x
      simp only [reflect, target, eq_comm (a := x.2.2)]
    simp_rw [fixed]
    exact hn

/-- Only lists with more than half the squared alphabet in both cuts remain. -/
def Mixed (t : Fin r → Term w) : Prop :=
  2^(2*w) < 2 * capacity t ∧
  2^(2*w) < 2 * capacity (fun j => CylinderShop.flip (t j))

theorem of_not_mixed (hw : 0 < w) (t : Fin r → Term w) (ht : ∀ j, Binary (t j))
    (small : ¬ Mixed t) : Separates 6 t := by
  by_cases h : 2 * capacity t ≤ 2^(2*w)
  · exact one_cut hw t ht h
  · exact reverse_cut t (one_cut hw _ (fun j => CylinderShop.flip_binary (ht j))
      (le_of_not_gt fun e => small ⟨lt_of_not_ge h,e⟩))

end FieldTarget.CylinderTest
end

#print axioms FieldTarget.CylinderTest.kernel
#print axioms FieldTarget.CylinderTest.one_cut
#print axioms FieldTarget.CylinderTest.reverse_cut
#print axioms FieldTarget.CylinderTest.of_not_mixed
