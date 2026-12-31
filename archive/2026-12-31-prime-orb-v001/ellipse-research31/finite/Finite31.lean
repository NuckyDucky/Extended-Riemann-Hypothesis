import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.ModEq
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Positivity

/-!
# Exact short-range estimates for the common ellipse
The kernel computes a histogram as an integer in radix 4096. Reduction modulo
4096^(D+1) retains norms at most D. Modulo 4095 then adds their counts without
carry, since there are at most 2679 points in the whole rectangle.
-/
noncomputable section
namespace E31
open Finset

def normRow (s k : ℤ) : ℤ := if s % 2 = 0 then (s/2+1+2*k)^2+(s/2+1+2*k)*(s/2)+6*(s/2)^2 else 2*(s+k)^2+(s+k)*(-k)+3*(-k)^2
def row (h : ℤ → ℂ) (s k : ℤ) : ℂ := if s % 2 = 0 then h (normRow s k) else -h (normRow s k)

theorem row_identity (s k : ℤ) :
    16 * normRow s k = (3*s + (if s%2 = 0 then 4 else 0) + 8*k)^2 + 23*s^2 := by
  by_cases hs : s % 2 = 0
  · simp only [normRow, ite_eq_left hs]
    generalize he : s / 2 = u
    rw [show s = 2*u by omega]
    ring
  · simp only [normRow, ite_eq_right hs]
    ring

namespace Short

def rectangle (a b : ℕ) : Finset (ℤ × ℤ) :=
  Icc (-(a:ℤ)) a ×ˢ Icc (-(b:ℤ)) b

def height (c : ℕ) : ℕ := if c = 1 then 23 else 6
def width (c : ℕ) : ℕ := if c = 1 then 28 else 6
def limit (c : ℕ) : ℕ := if c = 1 then 827 else 63
def box (c : ℕ) := rectangle (height c) (width c)

theorem size (c : ℕ) : (box c).card < 4095 := by
  by_cases hc : c = 1 <;>
    norm_num [box, height, width, rectangle, hc, Int.card_Icc]

theorem cover {s k : ℤ} {D c : ℕ} (hd : D ≤ limit c)
    (hn : normRow s k ≤ (D:ℤ)) : (s,k) ∈ box c := by
  let v := 3*s + (if s%2 = 0 then 4 else 0) + 8*k
  have he : v^2 + 23*s^2 ≤ 16*(D:ℤ) := by unfold v; rw [← row_identity]; omega
  have hv : v = 3*s + (if s%2 = 0 then 4 else 0) + 8*k := rfl
  by_cases hc : c = 1
  · simp only [limit, ite_eq_left hc] at hd
    have hs : -23 ≤ s ∧ s ≤ 23 := by
      constructor <;> by_contra! h
      · have hs' : s ≤ -24 := by omega
        nlinarith [sq_nonneg v, show (D:ℤ) ≤ 827 by omega]
      · have hs' : 24 ≤ s := by omega
        nlinarith [sq_nonneg v, show (D:ℤ) ≤ 827 by omega]
    have hb : -115 ≤ v ∧ v ≤ 115 := by
      constructor <;> by_contra! h
      · have hv' : v ≤ -116 := by omega
        nlinarith [sq_nonneg s, show (D:ℤ) ≤ 827 by omega]
      · have hv' : 116 ≤ v := by omega
        nlinarith [sq_nonneg s, show (D:ℤ) ≤ 827 by omega]
    simp only [box, rectangle, height, width, ite_eq_left hc, mem_product, mem_Icc]
    split at hv <;> omega
  · simp only [limit, ite_eq_right hc] at hd
    have hs : -6 ≤ s ∧ s ≤ 6 := by
      constructor <;> by_contra! h
      · have hs' : s ≤ -7 := by omega
        nlinarith [sq_nonneg v, show (D:ℤ) ≤ 63 by omega]
      · have hs' : 7 ≤ s := by omega
        nlinarith [sq_nonneg v, show (D:ℤ) ≤ 63 by omega]
    have hb : -31 ≤ v ∧ v ≤ 31 := by
      constructor <;> by_contra! h
      · have hv' : v ≤ -32 := by omega
        nlinarith [sq_nonneg s, show (D:ℤ) ≤ 63 by omega]
      · have hv' : 32 ≤ v := by omega
        nlinarith [sq_nonneg s, show (D:ℤ) ≤ 63 by omega]
    simp only [box, rectangle, height, width, ite_eq_right hc, mem_product, mem_Icc]
    split at hv <;> omega

def prefixCount (z D : ℕ) : ℕ := z % 4096^(D+1) % 4095

/-- Sparse integer histogram with certified decoding at every cutoff. -/
theorem decode {α : Type*} (S : Finset α) (hS : S.card < 4095)
    (f : α → ℕ) (D : ℕ) :
    prefixCount (∑ x ∈ S, 4096^f x) D =
      ∑ x ∈ S, if f x ≤ D then 1 else 0 := by
  let g (x : α) := if f x ≤ D then 4096^f x else (0:ℕ)
  let j (x : α) := if f x ≤ D then 1 else (0:ℕ)
  have low : (∑ x ∈ S, 4096^f x) ≡ (∑ x ∈ S, g x) [MOD 4096^(D+1)] := by
    refine Nat.ModEq.sum fun x _ => ?_
    unfold g
    split
    · exact Nat.ModEq.refl _
    · exact Nat.modEq_zero_iff_dvd.mpr (Nat.pow_dvd_pow _ (by omega))
  have count : (∑ x ∈ S, g x) ≡ (∑ x ∈ S, j x) [MOD 4095] := by
    refine Nat.ModEq.sum fun x _ => ?_
    by_cases h : f x ≤ D
    · simp only [g, j, ite_eq_left h]
      simpa only [one_pow] using (show 4096 ≡ 1 [MOD 4095] by decide).pow (f x)
    · simp only [g, j, ite_eq_right h, Nat.ModEq.refl]
  have gb : (∑ x ∈ S, g x) < 4096^(D+1) := by
    calc
      _ ≤ S.card • (4096^D : ℕ) := by
        refine S.sum_le_card_nsmul g _ fun x _ => ?_
        unfold g
        split
        · exact Nat.pow_le_pow_right (by decide) (by assumption)
        · exact Nat.zero_le _
      _ < 4096^(D+1) := by
        rw [smul_eq_mul, pow_succ', Nat.mul_lt_mul_right (show (0:ℕ) < 4096^D by positivity)]
        omega
  have jb : (∑ x ∈ S, j x) < 4095 := by
    have h : (∑ x ∈ S, j x) ≤ S.card • (1:ℕ) :=
      S.sum_le_card_nsmul j _ fun x _ => by unfold j; split <;> omega
    simpa using lt_of_le_of_lt h (by simpa using hS : S.card • (1:ℕ) < 4095)
  unfold prefixCount
  unfold Nat.ModEq at low count
  rw [low, Nat.mod_eq_of_lt gb, count, Nat.mod_eq_of_lt jb]

def accum (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => accum f n + f n

theorem accum_eq (f : ℕ → ℕ) (n : ℕ) : accum f n = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp [accum]
  | succ n ih => rw [accum, ih, sum_range_succ]

def symmSum (a : ℕ) (f : ℤ → ℕ) : ℕ :=
  accum (fun i => f ((i:ℤ) - a)) (2*a+1)

theorem symm_eq (a : ℕ) (f : ℤ → ℕ) :
    symmSum a f = ∑ i ∈ Icc (-(a:ℤ)) a, f i := by
  rw [symmSum, accum_eq]
  refine sum_bij (fun i _ => (i:ℤ) - a) ?_ ?_ ?_ ?_
  · intro i hi
    simp only [mem_Icc, mem_range] at *
    omega
  · intro i hi j hj h
    omega
  · intro j hj
    simp only [mem_Icc] at hj
    exact ⟨(j+a).toNat, mem_range.mpr (by omega), by omega⟩
  · intros; rfl

def index (c r : ℕ) (t : ℤ) (x : ℤ × ℤ) : ℕ :=
  if x.1 % 2 = t ∧ (normRow x.1 x.2).toNat % c = r
    then (normRow x.1 x.2).toNat else limit c + 1

def packed (c r : ℕ) (t : ℤ) : ℕ :=
  symmSum (height c) fun s => symmSum (width c) fun k => 4096 ^ index c r t (s,k)

def count (c D r : ℕ) (t : ℤ) : ℕ := prefixCount (packed c r t) D

theorem count_eq (c D r : ℕ) (t : ℤ) :
    count c D r t = ∑ x ∈ box c, if index c r t x ≤ D then 1 else 0 := by
  rw [count, ← decode (box c) (size c)]
  simp only [packed, box, rectangle, sum_product, symm_eq]

def variation (c D : ℕ) : ℕ :=
  accum (fun r => (count c D r 0 - count c D r 1) + (count c D r 1 - count c D r 0)) c

private theorem point (c D : ℕ) (h : ℤ → ℂ) (hc : 0 < c) (hd : D ≤ limit c)
    (hp : ∀ i : ℕ, i ≤ D → h i = h (i % c : ℕ)) (x : ℤ × ℤ) :
    (if normRow x.1 x.2 ≤ (D:ℤ) then row h x.1 x.2 else 0) =
      ∑ r ∈ range c,
        (((if index c r 0 x ≤ D then 1 else 0 : ℕ) : ℂ) -
         ((if index c r 1 x ≤ D then 1 else 0 : ℕ) : ℂ)) * h r := by
  obtain ⟨s,k⟩ := x
  let n := normRow s k
  have h0 : 0 ≤ n := by
    have a := row_identity s k
    unfold n
    nlinarith [sq_nonneg s, sq_nonneg (3*s + (if s%2 = 0 then 4 else 0) + 8*k)]
  by_cases hn : n ≤ (D:ℤ)
  · have he : h (normRow s k) = h (n.toNat % c : ℕ) := by
      have hh := hp n.toNat (by omega)
      rwa [Int.toNat_of_nonneg h0] at hh
    rw [sum_eq_single_of_mem (n.toNat % c) (mem_range.mpr (Nat.mod_lt _ hc))]
    · have hn' : n.toNat ≤ D := by omega
      have hD' : ¬limit c + 1 ≤ D := by omega
      by_cases hs : s%2 = 0
      · simp [row, index, hs, ← show n = normRow s k from rfl, hn, hn', hD']
        simpa [n] using he
      · have hs' : s%2 = 1 := by omega
        simp [row, index, hs', ← show n = normRow s k from rfl, hn, hn', hD']
        simpa [n] using he
    · intro r hr hne
      have hn' : n.toNat % c ≠ r := Ne.symm hne
      have hD' : ¬limit c + 1 ≤ D := by omega
      simp [index, ← show n = normRow s k from rfl, hn', hD']
  · have hi (t : ℤ) (r : ℕ) : ¬index c r t (s,k) ≤ D := by
      unfold index
      dsimp
      split <;> unfold n at hn <;> omega
    simp [hi, ← show n = normRow s k from rfl, hn]

def total (D : ℕ) (h : ℤ → ℂ) : ℂ :=
  ∑ s ∈ Icc (-23:ℤ) 23, ∑ k ∈ Icc (-28:ℤ) 28,
    if normRow s k ≤ (D : ℤ) then row h s k else 0

theorem total_eq (c D : ℕ) (h : ℤ → ℂ) (hc : 0 < c) (hd : D ≤ limit c)
    (hp : ∀ i : ℕ, i ≤ D → h i = h (i % c : ℕ)) :
    total D h = ∑ r ∈ range c, ((count c D r 0 : ℂ) - count c D r 1) * h r := by
  have hbox : box c ⊆ rectangle 23 28 := by
    intro x hx
    by_cases h1 : c = 1
    · simpa [box, height, width, h1] using hx
    · simp only [box, height, width, h1, ite_false, rectangle, mem_product, mem_Icc] at *
      omega
  have he : total D h =
      ∑ r ∈ range c, ((count c D r 0 : ℂ) - count c D r 1) * h r := by
    let f (x : ℤ × ℤ) := if normRow x.1 x.2 ≤ (D:ℤ) then row h x.1 x.2 else 0
    have ht : total D h = ∑ x ∈ rectangle 23 28, f x := by
      simp only [total, rectangle, sum_product, f]
      norm_num
    rw [ht, ← sum_subset hbox (f := f) (by
      intro x hx hnot
      exact ite_eq_right (fun H => hnot (cover hd H)))]
    simp only [f, point c D h hc hd hp]
    rw [sum_comm]
    simp only [count_eq, Nat.cast_sum, ← sum_sub_distrib, sum_mul]
  exact he

theorem estimate (c D : ℕ) (h : ℤ → ℂ) (hc : 0 < c) (hd : D ≤ limit c)
    (hp : ∀ i : ℕ, i ≤ D → h i = h (i % c : ℕ)) (hw : ∀ n, ‖h n‖ ≤ 1) :
    ‖total D h‖ ≤ variation c D := by
  rw [total_eq c D h hc hd hp, variation, accum_eq, Nat.cast_sum]
  refine le_trans (norm_sum_le _ _) (sum_le_sum fun r _ => ?_)
  rw [norm_mul]
  apply le_trans (mul_le_of_le_one_right (norm_nonneg _) (hw _))
  generalize count c D r 0 = x
  generalize count c D r 1 = y
  rcases le_total x y with hxy | hyx
  · rw [norm_sub_rev, ← Nat.cast_sub hxy, Complex.norm_natCast, Nat.sub_eq_zero_of_le hxy, zero_add]
  · rw [← Nat.cast_sub hyx, Complex.norm_natCast, Nat.sub_eq_zero_of_le hyx, add_zero]

def check (c u : ℕ) : ℕ → Bool
  | 0 => true
  | i+1 => check c u i && decide (variation c (i+1)^2 ≤ 4*u^2*(i+1))

theorem check_spec {c u n : ℕ} (h : check c u n = true)
    {d : ℕ} (hd : 1 ≤ d) (hle : d ≤ n) : variation c d ^ 2 ≤ 4*u^2*d := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [check, Bool.and_eq_true, decide_eq_true_eq] at h
    by_cases he : d = n+1
    · exact he.symm ▸ h.2
    · exact ih h.1 (by omega)

set_option maxRecDepth 8000
set_option maxHeartbeats 3000000

theorem one_ok : check 1 1 827 = true := by decide +kernel
theorem two_ok : check 2 2 63 = true := by decide +kernel
theorem three_ok : check 3 3 63 = true := by decide +kernel
theorem many_ok : check 64 4 63 = true := by decide +kernel

theorem periodic_mod {c : ℕ} {h : ℤ → ℂ} (hp : Function.Periodic h (c:ℤ)) (i : ℕ) :
    h i = h (i % c : ℕ) := by
  rw [Int.natCast_emod, Int.emod_def, mul_comm]
  exact (hp.sub_int_mul_eq _).symm

theorem twenty_three (n : ℕ) (hn : n ∈ Icc 1 23) :
    ((count 64 23 n 0 : ℤ) - count 64 23 n 1) =
      2 * (if n ∈ ({1,6,8,23} : Finset ℕ) then 1 else
        if n ∈ ({2,3,13,16} : Finset ℕ) then -1 else 0) := by
  obtain ⟨lo,hi⟩ := mem_Icc.mp hn
  interval_cases n <;> decide +kernel

end Short
open Short

theorem finite_table (a : ℕ → ℝ)
    (hrec : ∀ h : ℤ → ℂ, (∑ n ∈ Icc 1 23, (2 * (a n : ℂ)) * h n) = total 23 h)
    (n : ℕ) (hn : n ∈ Icc 1 23) :
    a n = if n ∈ ({1,6,8,23} : Finset ℕ) then 1 else
        if n ∈ ({2,3,13,16} : Finset ℕ) then -1 else 0 := by
  let h : ℤ → ℂ := fun i => if i = n then 1 else 0
  have hp (i : ℕ) (hi : i ≤ 23) : h i = h (i % 64 : ℕ) := by
    rw [Nat.mod_eq_of_lt (by omega : i < 64)]
  have h64 : n ∈ range 64 := mem_range.mpr (by have := mem_Icc.mp hn; omega)
  have he := hrec h
  rw [Short.total_eq 64 23 h (by decide) (by decide) hp,
    sum_eq_single_of_mem n hn (by intro i _ hi; rw [show h i = 0 by simp [h, hi], mul_zero]),
    sum_eq_single_of_mem n h64 (by intro i _ hi; rw [show h i = 0 by simp [h, hi], mul_zero])] at he
  simp only [h, ite_true, mul_one] at he
  have ht := Short.twenty_three n hn
  have ht' := congrArg (fun x : ℤ => (x : ℂ)) ht
  push_cast at ht'
  apply Complex.ofReal_injective
  simp only [apply_ite Complex.ofReal, Complex.ofReal_neg, Complex.ofReal_one, Complex.ofReal_zero]
  exact mul_left_cancel₀ (by norm_num : (2:ℂ) ≠ 0) (he.trans ht')

theorem finite_cover (s k : ℤ) (D : ℕ) (hd : D ≤ 827) (hn : normRow s k ≤ (D:ℤ)) :
    s ∈ Icc (-23:ℤ) 23 ∧ k ∈ Icc (-28:ℤ) 28 := by
  have ha := cover (c := 1) (D := D) (by simpa [limit] using hd) hn
  simpa [box, height, width, rectangle] using ha

theorem finite_rows (D c : ℕ) (h : ℤ → ℂ) (hD : 1 ≤ D) (hc : 0 < c)
    (hp : Function.Periodic h (c : ℤ)) (hw : ∀ n, ‖h n‖ ≤ 1)
    (hs : D ≤ 63 ∨ c = 1 ∧ D ≤ 827) :
    ‖∑ s ∈ Icc (-23:ℤ) 23, ∑ k ∈ Icc (-28:ℤ) 28,
      if normRow s k ≤ (D : ℤ) then row h s k else 0‖ ≤ 2 * c * Real.sqrt D := by
  suffices ∃ v : ℕ, ‖total D h‖ ≤ v ∧ v^2 ≤ 4*c^2*D by
    obtain ⟨v,hv,he⟩ := this
    refine le_trans hv ?_
    have hb : (v:ℝ)^2 ≤ 4*(c:ℝ)^2*D := by exact_mod_cast he
    have hsqrt : (2 * (c:ℝ) * Real.sqrt D)^2 = 4*(c:ℝ)^2*D := by
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg D)]
      ring
    exact le_of_sq_le_sq (hsqrt.symm ▸ hb) (by positivity)
  by_cases hl : c ≤ 3
  · have hd : D ≤ limit c := by unfold limit; split <;> omega
    refine ⟨_, estimate c D h hc hd (fun i _ => periodic_mod hp i) hw, ?_⟩
    interval_cases c
    · exact check_spec one_ok hD (by omega)
    · exact check_spec two_ok hD (by omega)
    · exact check_spec three_ok hD (by omega)
  · have hd : D ≤ 63 := by omega
    have hper (i : ℕ) (hi : i ≤ D) : h i = h (i % 64 : ℕ) := by
      rw [Nat.mod_eq_of_lt (by omega : i < 64)]
    refine ⟨_, estimate 64 D h (by decide) (by simpa [limit] using hd) hper hw, ?_⟩
    apply le_trans (check_spec many_ok hD hd)
    gcongr
    omega

#print axioms Short.decode
#print axioms Short.one_ok
#print axioms Short.two_ok
#print axioms Short.three_ok
#print axioms Short.many_ok
#print axioms Short.twenty_three
#print axioms finite_table
#print axioms finite_cover
#print axioms finite_rows

end E31


