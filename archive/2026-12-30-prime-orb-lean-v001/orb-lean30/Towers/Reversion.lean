import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Tactic.Choose
import Mathlib.Data.Nat.Multiplicity
import Mathlib.Tactic.Ring

namespace OrbTowers30.Reversion
open Finset PowerSeries
variable {A : Type*} [CommRing A]

def wt (n : ℕ) := (n+1)/2
def Weighted (D : A⟦X⟧) := ∀ i : ℕ, (2:A)^(wt i + 1) ∣ coeff i D

lemma power (D : A⟦X⟧) (h : Weighted D) (k n : ℕ) :
    (2:A)^(wt n + k) ∣ coeff n (D^k) := by
  induction k generalizing n with
  | zero =>
    rw [pow_zero,coeff_one]
    split
    · subst n; simp [wt]
    · exact dvd_zero _
  | succ k ih =>
    rw [pow_succ,coeff_mul]
    apply Finset.dvd_sum
    intro x hx
    have hs := Finset.mem_antidiagonal.mp hx
    have hw : wt n + (k+1) ≤ wt x.1 + k + (wt x.2 + 1) := by unfold wt; omega
    apply dvd_trans (pow_dvd_pow _ hw)
    rw [pow_add]
    exact mul_dvd_mul (ih _) (h _)

lemma small (units : ∀ u : ℕ, ¬ 2 ∣ u → IsUnit (u : A)) {k : ℕ} (hk : 0 < k) :
    (k:A) ∣ (2:A)^(k-1) := by
  obtain ⟨e,u,hu,he⟩ := Nat.exists_eq_pow_mul_and_not_dvd hk.ne' 2 (by decide)
  have hle : e < k := lt_of_lt_of_le Nat.lt_two_pow_self (Nat.le_of_dvd hk ⟨u,he⟩)
  apply dvd_trans _ (pow_dvd_pow _ (by omega : e ≤ k-1))
  rw [he, Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  obtain ⟨v,hv⟩ := (units u hu).exists_right_inv
  exact ⟨v, by rw [mul_assoc, hv, mul_one]⟩

lemma price {m k : ℕ} (hm : 0 < m) (hk : 0 < k) :
    m ∣ (m+k-1).choose k * k := by
  have ha := Nat.add_one_mul_choose_eq (m+k-2) (k-1)
  have hb := Nat.choose_mul_succ_eq (m+k-2) (k-1)
  rw [show m+k-2+1=m+k-1 by omega, show k-1+1=k by omega] at ha
  rw [show m+k-2+1=m+k-1 by omega, show m+k-1-(k-1)=m by omega] at hb
  rw [← ha, mul_comm, hb]
  exact dvd_mul_left _ _

/-- Nonconstant part of (1+D)^(-m), truncated at degree n. -/
noncomputable def expansion (D : A⟦X⟧) (m n : ℕ) :=
  ∑ k ∈ Icc 1 n, (-1:A)^k * ((m+k-1).choose k : A) * coeff n (D^k)

lemma transfer (units : ∀ u : ℕ, ¬ 2 ∣ u → IsUnit (u : A))
    (D : A⟦X⟧) (h : Weighted D) {m : ℕ} (hm : 0 < m) (n : ℕ) :
    (m:A) * 2^(wt n+1) ∣ expansion D m n := by
  apply Finset.dvd_sum
  intro k hk
  have hpos := (mem_Icc.mp hk).1
  obtain ⟨z,hz⟩ := power D h k n
  obtain ⟨x,hx⟩ := small units hpos
  obtain ⟨u,hu⟩ := price hm hpos
  have hu' := congrArg (Nat.cast : ℕ → A) hu
  simp only [Nat.cast_mul] at hu'
  rw [hz, show wt n + k = wt n+1 + (k-1) by omega, pow_add _ (wt n+1) (k-1), hx]
  refine ⟨(-1:A)^k * u * x * z, ?_⟩
  calc
    _ = ((↑((m+k-1).choose k) : A) * k) * 2^(wt n+1) * (-1:A)^k * x * z := by ring
    _ = _ := by rw [hu']; ring

variable [IsDomain A] [CharZero A]

omit [CharZero A] in
lemma cancel {x y z : A} (hx : x ≠ 0) (h : x * y ∣ x * z) : y ∣ z := by
  obtain ⟨u,hu⟩ := h
  rw [mul_assoc] at hu
  exact ⟨u, mul_left_cancel₀ hx hu⟩

/-- The coefficient formulas from Lagrange inversion and the trace identity imply
both divisibility conclusions in Lemma 117.1. The index-one identity P₁ = -1
is kept separate from the higher coefficients. -/
theorem inverse_branches (units : ∀ u : ℕ, ¬ 2 ∣ u → IsUnit (u : A))
    (D S T P : A⟦X⟧) (hw : Weighted D)
    (hS : coeff 0 S = 0) (hP : coeff 0 P = 0)
    (ht : coeff 1 T = 2)
    (hs : ∀ m : ℕ, 1 ≤ m → (m:A) * coeff m S = expansion D m (2*m-1))
    (hr : ∀ m : ℕ, 2 ≤ m → (m:A) * coeff m T = 2 * expansion D m (2*m-2))
    (hp : ∀ m : ℕ, 2 * coeff m P = coeff m (S*S) - coeff m T) :
    (∀ m : ℕ, (2:A)^(m+1) ∣ coeff m S) ∧
    coeff 0 P = 0 ∧ coeff 1 P = -1 ∧ ∀ m : ℕ, 2 ≤ m → (2:A)^m ∣ coeff m P := by
  have h : ∀ m : ℕ, (2:A)^(m+1) ∣ coeff m S := by
    intro m
    by_cases hm : 1 ≤ m
    · apply cancel (show (m:A) ≠ 0 by exact_mod_cast (by omega : m ≠ 0))
      rw [hs m hm]
      have ha := transfer units D hw hm (2*m-1)
      rwa [show wt (2*m-1)=m by unfold wt; omega] at ha
    · rw [show m=0 by omega,hS]
      exact dvd_zero _
  refine ⟨h,hP,?_,?_⟩
  · apply mul_left_cancel₀ (show (2:A) ≠ 0 by exact_mod_cast (by decide : (2:ℕ) ≠ 0))
    rw [hp,ht,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => coeff i S * coeff j S)]
    simp [sum_range_succ,hS]
  · intro m hm
    apply cancel (show (2:A) ≠ 0 by exact_mod_cast (by decide : (2:ℕ) ≠ 0))
    rw [hp]
    apply dvd_sub
    · rw [coeff_mul]
      apply Finset.dvd_sum
      intro x hx
      have hs' := Finset.mem_antidiagonal.mp hx
      rw [← pow_succ']
      apply dvd_trans (pow_dvd_pow _ (by omega : m+1 ≤ x.1+1+(x.2+1)))
      rw [pow_add]
      exact mul_dvd_mul (h _) (h _)
    · apply cancel (show (m:A) ≠ 0 by exact_mod_cast (by omega : m ≠ 0))
      rw [hr m hm, mul_left_comm (m:A)]
      apply mul_dvd_mul_left
      have ha := transfer units D hw (by omega : 0 < m) (2*m-2)
      rwa [show wt (2*m-2)+1=m by unfold wt; omega] at ha

#print axioms inverse_branches
section
omit [CharZero A] [IsDomain A]

def UnitWeight (Y : A⟦X⟧) : Prop := coeff 0 Y = 1 ∧
  ∀ m : ℕ, 1 ≤ m → (2:A)^(m+1) ∣ coeff m Y

lemma trunc_mul (B Q : A⟦X⟧) (n : ℕ) :
    coeff n (B * Q) = ∑ i ∈ range (n+1), coeff i B * coeff (n-i) Q := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => coeff i B * coeff j Q)]

lemma unit_product {Y : A⟦X⟧} (hy : UnitWeight Y) (m : ℕ) (hm : 1 ≤ m) :
    (2:A)^(m+1) ∣ coeff m (Y * Y) := by
  rw [trunc_mul]
  apply Finset.dvd_sum
  intro i hi
  have hle : i ≤ m := by simpa using hi
  by_cases h0 : i = 0
  · subst i; simp only [Nat.sub_zero]; exact dvd_mul_of_dvd_right (hy.2 m hm) _
  by_cases he : i=m
  · subst i; exact dvd_mul_of_dvd_left (hy.2 m hm) _
  apply dvd_trans (pow_dvd_pow _ (by omega : m+1 ≤ i+1+(m-i+1)))
  rw [pow_add]
  exact mul_dvd_mul (hy.2 i (by omega)) (hy.2 _ (by omega))

/-- Y = -P/u, D = S/(2u), C = H(-4u)^(-2). -/
theorem ratio (Y D C : A⟦X⟧) (hy : UnitWeight Y)
    (hd : ∀ m : ℕ, (2:A)^(m+1) ∣ coeff m D)
    (hc : C * (Y + X * (D*D)) = Y*Y) :
    UnitWeight C := by
  let Z := Y + X * (D*D)
  have hz : UnitWeight Z := by
    constructor
    · have h := hy.1
      simp only [coeff_zero_eq_constantCoeff] at h ⊢
      simp [Z,h]
    · intro m hm
      obtain _ | n := m
      · omega
      unfold Z
      rw [map_add, ← pow_one (X : A⟦X⟧), coeff_X_pow_mul, trunc_mul]
      apply dvd_add (hy.2 _ hm)
      apply Finset.dvd_sum
      intro i hi
      have hle : i ≤ n := by simpa using hi
      rw [show n+1+1 = i+1+(n-i+1) by omega,pow_add]
      exact mul_dvd_mul (hd _) (hd _)
  change C * Z = Y*Y at hc
  constructor
  · have hh := congrArg (coeff 0) hc
    simpa [trunc_mul,hz.1,hy.1] using hh
  · intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro hn
      have he := congrArg (coeff n) hc
      rw [trunc_mul, sum_range_succ, Nat.sub_self, hz.1, mul_one] at he
      rw [show coeff n C = coeff n (Y*Y) -
            ∑ i ∈ range n, coeff i C * coeff (n-i) Z by rw [← he,add_sub_cancel_left]]
      apply dvd_sub (unit_product hy n hn)
      apply Finset.dvd_sum
      intro i hi
      have hi' := mem_range.mp hi
      by_cases h0 : i=0
      · subst i
        rw [Nat.sub_zero]
        exact dvd_mul_of_dvd_right (hz.2 n hn) _
      apply dvd_trans (pow_dvd_pow _ (by omega : n+1 ≤ i+1+(n-i+1)))
      rw [pow_add]
      exact mul_dvd_mul (ih i hi' (by omega)) (hz.2 _ (by omega))

#print axioms ratio

theorem cbound {K : Type*} [CommRing K] [IsDomain K] [CharZero K]
    (f : A →+* K) (C : A⟦X⟧) (hC : UnitWeight C) (j : ℕ) (hj : 1 ≤ j)
    (c : K) (hc : f (coeff j C) = (-4)^j * c) :
    ∃ r : A, f r = 2^(j-1) * c := by
  obtain ⟨r,hr⟩ := hC.2 j hj
  refine ⟨(-1:A)^j * r, ?_⟩
  rw [hr,map_mul,map_pow,map_ofNat] at hc
  rw [map_mul,map_pow,map_neg,map_one]
  apply mul_left_cancel₀ (show (2:K)^(j+1) ≠ 0 by
    exact pow_ne_zero _ (by exact_mod_cast (by decide : (2:ℕ) ≠ 0)))
  rw [mul_left_comm, hc, ← mul_assoc, ← mul_pow]
  rw [show (-1:K) * -4 = 2^2 by ring,← pow_mul,← mul_assoc,← pow_add,
    show j+1+(j-1)=2*j by omega]

#print axioms cbound

/-- Build the normalized ratio in the original ring directly from S and P. -/
theorem normalized_ratio (S P : A⟦X⟧)
    (hs : ∀ m : ℕ, (2:A)^(m+1) ∣ coeff m S)
    (hp : coeff 1 P = -1) (hpm : ∀ m : ℕ, 2 ≤ m → (2:A)^m ∣ coeff m P) :
    ∃ Y D C : A⟦X⟧, (∀ m, coeff m Y = -coeff (m+1) P) ∧
      (∀ m, 2 * coeff m D = coeff (m+1) S) ∧
      C * (Y + X * (D*D)) = Y*Y ∧ UnitWeight C := by
  let Y := PowerSeries.mk (fun i => -coeff (i+1) P)
  have hy : UnitWeight Y := by
    constructor
    · simp [Y,hp]
    · intro m hm
      unfold Y
      rw [coeff_mk]
      exact dvd_neg.mpr (hpm (m+1) (by omega))
  choose u hu using hs
  let D := PowerSeries.mk (fun i => (2:A)^(i+1) * u (i+1))
  have hd : ∀ i : ℕ, (2:A)^(i+1) ∣ coeff i D := by
    intro i
    unfold D
    rw [coeff_mk]
    exact dvd_mul_right _ _
  have hz : IsUnit (Y + X * (D*D)) := by
    apply PowerSeries.isUnit_iff_constantCoeff.mpr
    have hh := hy.1
    rw [coeff_zero_eq_constantCoeff] at hh
    simp [hh]
  obtain ⟨v,hv⟩ := hz.exists_left_inv
  have he : (Y*Y*v) * (Y + X * (D*D)) = Y*Y := by rw [mul_assoc,hv,mul_one]
  refine ⟨Y,D,Y*Y*v,fun m => by simp [Y],?_,he,ratio Y D _ hy hd he⟩
  intro i
  unfold D
  rw [coeff_mk, hu (i+1), pow_succ' (2:A) (i+1), mul_assoc]

#print axioms normalized_ratio


end
end OrbTowers30.Reversion

