import OrbSeparation

/-!
# The closed error bound for the integer crossing test

At the endpoint the total error can reach one. If it did,
all entries of the separating test would saturate their box.
Its diagonal sum would then be even. This keeps the integer
argument valid at the endpoint, including the unit box.
-/
noncomputable section
namespace PrimeOrb.Parity
open Finset Filter FieldTarget FieldTarget.CylinderTest FieldTarget.AxisTables
open OAI.NumberTheory.Transcendence.Tensor.Diagonal.Crossing
open scoped Classical
set_option maxHeartbeats 1350000
set_option maxRecDepth 5000

theorem closed {I J : Type} [Fintype I] [Fintype J] (Y : I → ℤ)
    (W : J → I → ℤ) (f : I → ℤ) (b : J → ℝ) (Q : ℤ)
    (hY : ∀ i, |Y i| ≤ 1) (hw : ∑ i, |f i| ≤ Q)
    (hs : |∑ i, f i * Y i| < Q) (evenQ : 2 ∣ Q)
    (par : ∑ i, |f i| = Q → 2 ∣ ∑ i, f i * Y i)
    (kill : ∀ j, ∑ i, f i * W j i = 0)
    (approx : ∀ i, ∃ z : ℤ, |(Y i : ℝ) - ∑ j, b j * (W j i : ℝ) - Q * (z : ℝ)|
      ≤ (Q : ℝ)⁻¹) : ∑ i, f i * Y i = 0 := by
  by_cases sat : ∑ i, |f i| = Q
  case neg => exact detect Y W f b Q hY (lt_of_le_of_ne hw sat) kill approx
  choose z hz using approx
  have hQ : 0 < Q := lt_of_le_of_lt (abs_nonneg _) hs
  have hQ' : (0:ℝ) < Q := by exact_mod_cast hQ
  let s := ∑ i, f i * Y i
  let t := ∑ i, f i * z i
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
  have small : |((s - Q*t : ℤ) : ℝ)| ≤ 1 := by
    rw [eq]
    apply le_trans (abs_sum_le_sum_abs ..)
    calc
      _ ≤ ∑ i, |(f i:ℝ)| * (Q:ℝ)⁻¹ := by
        apply sum_le_sum
        intro i _
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (hz i) (abs_nonneg _)
      _ ≤ 1 := by
        rw [← sum_mul, mul_inv_le_iff₀ hQ', one_mul]
        exact_mod_cast hw
  have le : |s - Q*t| ≤ 1 := by exact_mod_cast small
  have parD : 2 ∣ s - Q*t := dvd_sub (par sat) (dvd_mul_of_dvd_left evenQ _)
  have both := abs_le.mp le
  have eqz : s - Q*t = 0 := by omega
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

variable {w C D : ℕ}

theorem target_mass (w : ℕ) : ∑ x : Quad w, target x = (2:ℤ)^(2*w) := by
  rw [Fintype.sum_prod_type]
  have row (a : Pair w) : ∑ b : Pair w, target (a,b) = 1 := by
    simp [target, ← Prod.ext_iff]
  simp_rw [row]
  rw [sum_const, card_univ,card_pair,nsmul_eq_mul,mul_one]
  norm_cast

theorem sharp {ι : Type} [Fintype ι] (hw : 0 < w)
    (f : Quad w → ℤ) (hf : ∀ x, |f x| ≤ 2^(C*w))
    (W : ι → Quad w → ℤ) (b : ι → ℝ)
    (kill : ∀ j, ∑ x, f x * W j x = 0)
    (app : ∀ x, ∃ z : ℤ, |(target x:ℝ) - ∑ j, b j * (W j x:ℝ) -
      2^((C+4)*w) * (z:ℝ)| ≤ (2^((C+4)*w):ℝ)⁻¹) :
    ∑ x, f x * target x = 0 := by
  have Q : (∑ _x : Quad w, (2:ℤ)^(C*w)) = 2^((C+4)*w) := by
    rw [sum_const,card_univ,card_quad,nsmul_eq_mul]
    push_cast
    rw [← pow_add,add_mul,add_comm]
  have lt : (2:ℤ)^(C*w) * (∑ x : Quad w, target x) < 2^((C+4)*w) := by
    rw [target_mass,← pow_add,add_mul]
    exact pow_lt_pow_right₀ (by norm_num) (by omega)
  refine closed target W f b (2^((C+4)*w)) ?_ ((sum_le_sum (fun x _ => hf x)).trans_eq Q)
    ?_ (dvd_pow_self _ (by positivity)) ?_ kill (by push_cast; exact app)
  · intro x
    unfold target
    split <;> norm_num
  · refine lt_of_le_of_lt (abs_sum_le_sum_abs ..) (lt_of_le_of_lt ?_ lt)
    rw [mul_sum]
    apply sum_le_sum
    intro x _
    have pos : 0 ≤ target x := by unfold target; split <;> norm_num
    rw [abs_mul,abs_of_nonneg pos]
    exact mul_le_mul_of_nonneg_right (hf x) pos
  · intro sat
    have full (x : Quad w) : |f x| = 2^(C*w) :=
      (sum_eq_sum_iff_of_le (fun i _ => hf i)).mp (sat.trans Q.symm) x (mem_univ _)
    have par : 2 ∣ (2:ℤ)^(C*w) * ∑ x : Quad w, target x := by
      rw [target_mass]
      exact dvd_mul_of_dvd_right (dvd_pow_self _ (by positivity)) _
    have diff : 2 ∣ (2:ℤ)^(C*w) * (∑ x : Quad w, target x) - (∑ x, f x * target x) := by
      rw [mul_sum,←sum_sub_distrib]
      apply Finset.dvd_sum
      intro x _
      rw [← sub_mul]
      apply dvd_mul_of_dvd_left
      have h := full x
      by_cases p : 0 ≤ f x
      · rw [abs_of_nonneg p] at h
        rw [h,sub_self]
        exact dvd_zero _
      · rw [abs_of_neg (lt_of_not_ge p)] at h
        refine ⟨-f x,?_⟩
        omega
    simpa using dvd_sub par diff

theorem blocks_four (hw : 0 < w) (htest : Tests C D w) : ¬ RootedPrice.Fit (C+4) D w := by
  rintro ⟨l,code,inj,r,t,c,hr,ht,_,ok⟩
  obtain ⟨f,hf,hz,ne⟩ := htest r t hr ht
  let E : ℝ := 2 ^ (-((((C+4)+9)*w : ℕ) : ℤ))
  refine ne (sharp hw f hf (fun j => CylinderTest.read (t j)) (fun j => E * (c j:ℝ)) hz ?_)
  · rintro ⟨⟨a,b⟩,d,g⟩
    obtain ⟨z,h⟩ := ok a b d g
    refine ⟨z,?_⟩
    simpa only [CylinderWire.crossing_eq,inj.eq_iff,CylinderTest.read,target,Int.cast_ite,Int.cast_one,
      Int.cast_zero,Int.cast_pow,Int.cast_ofNat,Int.cast_mul,CylinderShop.around,E,mul_assoc] using h

end PrimeOrb.Parity
end
#print axioms PrimeOrb.Parity.closed
#print axioms PrimeOrb.Parity.target_mass
#print axioms PrimeOrb.Parity.sharp
#print axioms PrimeOrb.Parity.blocks_four
