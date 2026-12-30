import CylinderRelation
import RootedPrice

/-!
# An exact integer formulation of the cylinder obstruction

Comparison copy of verification/cylinder-crossing/CylinderSeparation.lean.
The last simplification of fit splits on the equality itself to accommodate
different decidable equality instances in the joined imports. Statements
and the remaining proofs are unchanged.

The forward implication uses the project's simultaneous-residue theorem.
In the reverse direction, a short integer test makes the approximation
error less than one and keeps the entire signed reading below the modulus.
-/
noncomputable section
open Finset Filter
open OAI.NumberTheory.Transcendence.Tensor.Diagonal.Crossing
open scoped Classical

namespace FieldTarget.CylinderTest
open AxisTables


variable {w r A D C : ℕ}

/-- A list that no short integer test separates gives a fit for every
injective code through the same crossing identity. -/
theorem fit (hw : 0 < w) (h : ¬ Tests (2*A+3) D w) :
    RootedPrice.Fit A D w := by
  unfold Tests at h
  push Not at h
  obtain ⟨r,t,hr,ht,bad⟩ := h
  obtain ⟨c,hc,ok⟩ := AxisResidue.dyadic A w hw (card_quad w) (fun j => read (t j))
    target (fun j => read_bound _ (ht j)) (by
      intro f hf hz
      have zero : ∑ x, f x * target x = 0 := by
        by_contra ne
        exact bad ⟨f,fun x => by exact_mod_cast hf x,fun j => by exact_mod_cast hz j,ne⟩
      exact_mod_cast zero)
  refine ⟨w,CylinderWire.encode,CylinderWire.encode_injective,r,t,c,hr,ht,hc,?_⟩
  intro a b d g
  obtain ⟨z,hz⟩ := ok ((a,b),(d,g))
  refine ⟨z,?_⟩
  rw [CylinderWire.binary]
  by_cases e : a = d ∧ b = g
  · simpa only [target,read,CylinderShop.around,Int.cast_ite,Int.cast_one,Int.cast_zero,ite_eq_left e] using hz
  · simpa only [target,read,CylinderShop.around,Int.cast_ite,Int.cast_one,Int.cast_zero,ite_eq_right e] using hz

theorem tests (hw : 0 < w) (h : ¬ RootedPrice.Fit A D w) : Tests (2*A+3) D w :=
  of_not_not fun hn => h (fit hw hn)

theorem of_block (h : RootedPrice.Obstruction) : Separation := by
  obtain ⟨A,D,hD,late⟩ := h
  refine ⟨2*A+3,D,hD,?_⟩
  exact (late.and_eventually (eventually_gt_atTop 0)).mono fun _ p => tests p.2 p.1

/-- A short integer test survives simultaneous archimedean and modular error.
The coefficients of the approximant can even be arbitrary reals. -/
theorem detect {I J : Type} [Fintype I] [Fintype J] (Y : I → ℤ)
    (W : J → I → ℤ) (f : I → ℤ) (b : J → ℝ) (Q : ℤ)
    (hY : ∀ i, |Y i| ≤ 1) (hw : ∑ i, |f i| < Q)
    (kill : ∀ j, ∑ i, f i * W j i = 0)
    (approx : ∀ i, ∃ z : ℤ, |(Y i : ℝ) - ∑ j, b j * (W j i : ℝ) - Q * (z : ℝ)|
      ≤ (Q : ℝ)⁻¹) : ∑ i, f i * Y i = 0 := by
  choose z hz using approx
  have hQ : 0 < Q := lt_of_le_of_lt (sum_nonneg fun i _ => abs_nonneg _) hw
  have hQ' : (0:ℝ) < Q := by exact_mod_cast hQ
  let s := ∑ i, f i * Y i
  let t := ∑ i, f i * z i
  have hs : |s| < Q := by
    apply lt_of_le_of_lt _ hw
    apply (abs_sum_le_sum_abs ..).trans
    apply sum_le_sum
    intro i _
    rw [abs_mul]
    simpa using mul_le_mul_of_nonneg_left (hY i) (abs_nonneg (f i))
  have vanish : (∑ i, (f i:ℝ) * (∑ j, b j * (W j i : ℝ))) = 0 := by
    simp_rw [mul_sum]
    rw [sum_comm]
    apply sum_eq_zero
    intro j _
    simp_rw [mul_left_comm (↑(f _) : ℝ) (b j)]
    rw [← mul_sum]
    have h : (∑ i, (f i:ℝ) * (W j i:ℝ)) = 0 := by exact_mod_cast kill j
    rw [h,mul_zero]
  let err (i : I) := (Y i:ℝ) - ∑ j, b j * (W j i:ℝ) - Q * (z i:ℝ)
  have eq : ((s - Q*t : ℤ) : ℝ) = ∑ i, (f i:ℝ) * err i := by
    simp only [err,mul_sub,sum_sub_distrib,vanish,sub_zero]
    simp only [s,t,Int.cast_sub,Int.cast_mul,Int.cast_sum,mul_sum]
    apply congrArg (fun u => (∑ i, (f i:ℝ) * (Y i:ℝ)) - u)
    exact sum_congr rfl fun i _ => mul_left_comm _ _ _
  have small : |((s - Q*t : ℤ) : ℝ)| < 1 := by
    rw [eq]
    apply lt_of_le_of_lt (abs_sum_le_sum_abs ..)
    calc
      _ ≤ ∑ i, |(f i:ℝ)| * (Q:ℝ)⁻¹ := by
        apply sum_le_sum
        intro i _
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (hz i) (abs_nonneg _)
      _ < 1 := by
        rw [← sum_mul, mul_inv_lt_iff₀ hQ', one_mul]
        exact_mod_cast hw
  have eqz : s - Q*t = 0 := by
    by_contra ne
    have h : (1 : ℝ) ≤ |((s - Q*t : ℤ) : ℝ)| := by exact_mod_cast Int.one_le_abs ne
    exact (not_lt_of_ge h) small
  by_contra ne
  have nt : t ≠ 0 := by
    intro e
    apply ne
    change s = 0
    simpa only [e,mul_zero,sub_zero] using eqz
  have lo : Q ≤ |s| := by
    rw [sub_eq_zero.mp eqz,abs_mul,abs_of_pos hQ]
    simpa using mul_le_mul_of_nonneg_left (Int.one_le_abs nt) hQ.le
  exact (not_lt_of_ge lo) hs

theorem blocks (hw : 0 < w) (htest : Tests C D w) : ¬ RootedPrice.Fit (C+5) D w := by
  rintro ⟨l,code,inj,r,t,c,hr,ht,_,ok⟩
  obtain ⟨f,hf,hz,ne⟩ := htest r t hr ht
  let E : ℝ := 2 ^ (-((((C+5)+9)*w : ℕ) : ℤ))
  refine ne (detect target (fun j => read (t j)) f (fun j => E * (c j:ℝ))
    (2 ^ ((C+5)*w)) ?_ ?_ hz ?_)
  · intro x
    unfold target
    split <;> norm_num
  · calc
      _ ≤ ∑ _x : Quad w, (2:ℤ)^(C*w) := sum_le_sum fun i _ => hf i
      _ < _ := by
        rw [sum_const,card_univ,card_quad,nsmul_eq_mul]
        push_cast
        rw [← pow_add]
        apply pow_lt_pow_right₀ (by norm_num)
        rw [add_mul]
        omega
  · rintro ⟨⟨a,b⟩,d,g⟩
    obtain ⟨z,h⟩ := ok a b d g
    refine ⟨z,?_⟩
    simpa only [CylinderWire.crossing_eq,inj.eq_iff,read,target,Int.cast_ite,Int.cast_one,
      Int.cast_zero,Int.cast_pow,Int.cast_ofNat,Int.cast_mul,CylinderShop.around,E,mul_assoc] using h

theorem block (h : Separation) : RootedPrice.Obstruction := by
  obtain ⟨C,D,hD,late⟩ := h
  exact ⟨C+5,D,hD,(late.and_eventually (eventually_gt_atTop 0)).mono fun _ p =>
    blocks p.2 p.1⟩

theorem equivalence : Separation ↔ RootedPrice.Obstruction := ⟨block, of_block⟩

end FieldTarget.CylinderTest
end

#print axioms FieldTarget.CylinderTest.fit
#print axioms FieldTarget.CylinderTest.of_block
#print axioms FieldTarget.CylinderTest.detect
#print axioms FieldTarget.CylinderTest.blocks
#print axioms FieldTarget.CylinderTest.block
#print axioms FieldTarget.CylinderTest.equivalence
