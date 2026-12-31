import Mathlib.Basic.Complex.BigOperators
import Mathlib.Data.Nat.Cast.Field
import Mathlib.Tactic.Ring
import Mathlib.NumberTheory.ArithmeticFunction.Zeta
import Mathlib.Analysis.Complex.Norm
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Tactic.Positivity

noncomputable section
namespace E31.Deletion
open Finset ArithmeticFunction

open scoped ArithmeticFunction.zeta

def supported (D n : ℕ) : Prop := ∀ p : ℕ, p.Prime → p ∣ n → p ∣ D

open Classical in
def cut (P : ℕ → Prop) (b : ArithmeticFunction ℝ) : ArithmeticFunction ℝ :=
  ⟨fun n => if P n then b n else 0, by simp⟩

theorem cut_apply (P : ℕ → Prop) [DecidablePred P] (b : ArithmeticFunction ℝ) (n : ℕ) :
    cut P b n = if P n then b n else 0 := by
  by_cases h : P n <;> simp [cut,h]

theorem cut_mult {P : ℕ → Prop} (h1 : P 1)
    (hm : ∀ m n : ℕ, Nat.Coprime m n → (P (m*n) ↔ P m ∧ P n))
    {b : ArithmeticFunction ℝ} (hb : b.IsMultiplicative) :
    (cut P b).IsMultiplicative := by
  classical
  refine ⟨by rw [cut_apply, ite_eq_left h1, hb.1], ?_⟩
  intro m n h
  rw [cut_apply, cut_apply, cut_apply, hm m n h, hb.2 h]
  by_cases h₁ : P m <;> by_cases h₂ : P n <;> simp [h₁,h₂]

theorem supp_mult (D : ℕ) {b : ArithmeticFunction ℝ} (hb : b.IsMultiplicative) :
    (cut (supported D) b).IsMultiplicative := by
  apply cut_mult _ _ hb
  · exact fun p hp hd => (hp.not_dvd_one hd).elim
  intro m n _
  constructor
  · intro h
    exact ⟨fun p hp hd => h p hp (dvd_mul_of_dvd_left hd _),
           fun p hp hd => h p hp (dvd_mul_of_dvd_right hd _)⟩
  rintro ⟨hm,hn⟩ p hp hd
  exact (hp.dvd_mul.mp hd).elim (hm p hp) (hn p hp)

theorem supp_power {p D : ℕ} (hp : p.Prime) (j : ℕ) :
    supported D (p^j) ↔ j = 0 ∨ p ∣ D := by
  constructor
  · intro h
    by_cases hj : j = 0
    · exact Or.inl hj
    exact Or.inr (h p hp (dvd_pow_self p hj))
  rintro (rfl|hd) q hq he
  · exact (hq.not_dvd_one (by simpa using he)).elim
  exact (hq.dvd_of_dvd_pow he).trans hd

private theorem eval_pow {p : ℕ} (hp : p.Prime) (j : ℕ) (f g : ArithmeticFunction ℝ) :
    (f * g) (p^j) = ∑ i ∈ Finset.range (j+1), f (p^i) * g (p^(j-i)) := by
  rw [ArithmeticFunction.mul_apply,
    Nat.sum_divisorsAntidiagonal (fun d k => f d * g k),Nat.sum_divisors_prime_pow hp]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hij := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  have hd : p^j / p^i = p^(j-i) := by
    conv_lhs => lhs; rw [← Nat.add_sub_of_le hij,pow_add]
    exact Nat.mul_div_cancel_left _ (pow_pos hp.pos i)
  rw [hd]

theorem delete (D : ℕ) {a b : ArithmeticFunction ℝ}
    (ha : a.IsMultiplicative) (hb : b.IsMultiplicative) (hi : b*a = 1) :
    cut (supported D) b * a = cut (fun n => n.Coprime D) a := by
  classical
  apply (IsMultiplicative.eq_iff_eq_on_prime_powers _ ((supp_mult D hb).mul ha) _
    (cut_mult (by simp) (fun _ _ _ => Nat.coprime_mul_iff_left) ha)).mpr
  intro p j hp
  by_cases hj : j = 0
  · subst j
    simp [cut_apply, (supp_mult D hb).mul ha |>.1, ha.1]
  simp only [cut_apply, Nat.coprime_pow_left_iff (Nat.pos_of_ne_zero hj), hp.coprime_iff_not_dvd]
  by_cases hd : p ∣ D
  · rw [ite_eq_right (not_not.mpr hd), eval_pow hp]
    have he := congrArg (fun f : ArithmeticFunction ℝ => f (p^j)) hi
    change (b*a) (p^j) = (1 : ArithmeticFunction ℝ) (p^j) at he
    rw [eval_pow hp, one_apply_ne (ne_of_gt (one_lt_pow₀ hp.one_lt hj))] at he
    simpa only [cut_apply, supp_power hp, hd, or_true, ite_true] using he
  rw [ite_eq_left hd, eval_pow hp, sum_eq_single_of_mem 0 (by simp)]
  · simp [(supp_mult D hb).1]
  intro i _ hi'
  simp [cut_apply, supp_power hp, hd, hi']

theorem short_period (h : ℤ → ℂ) {c : ℕ} (hh : Function.Periodic h (c : ℤ)) (d : ℕ) :
    Function.Periodic (fun k : ℤ => h (d*k)) ((c / c.gcd d : ℕ) : ℤ) := by
  have he : d * (c / c.gcd d) = (d / c.gcd d) * c := by
    calc
      _ = (d / c.gcd d * c.gcd d) * (c / c.gcd d) := by
        rw [Nat.div_mul_cancel (Nat.gcd_dvd_right c d)]
      _ = _ := by rw [mul_assoc, Nat.mul_div_cancel' (Nat.gcd_dvd_left c d)]
  intro k
  dsimp only
  rw [mul_add, ← Nat.cast_mul, he, Nat.cast_mul]
  exact hh.nat_mul _ _

#print axioms delete

#print axioms short_period



theorem finite_cut (D : ℕ) {b : ArithmeticFunction ℝ} (hb : b.IsMultiplicative)
    (hdeg : ∀ p : ℕ, p.Prime → ∀ j : ℕ, b (p^(j+3)) = 0) :
    cut (supported D) b = cut (fun d => d ∣ D^2) b := by
  classical
  have hm : ∀ m n : ℕ, m.Coprime n → (m*n ∣ D^2 ↔ m ∣ D^2 ∧ n ∣ D^2) := by
    intro m n hc
    exact ⟨fun h => ⟨(dvd_mul_right m n).trans h,(dvd_mul_left n m).trans h⟩,
      fun h => hc.mul_dvd_of_dvd_of_dvd h.1 h.2⟩
  apply (IsMultiplicative.eq_iff_eq_on_prime_powers _ (supp_mult D hb) _
    (cut_mult (P := fun d => d ∣ D^2) (one_dvd _) hm hb)).mpr
  intro p j hp
  simp only [cut_apply, supp_power hp]
  match j with
  | 0 => simp
  | 1 =>
    simp only [pow_one, Nat.one_ne_zero, false_or]
    have h : p ∣ D^2 ↔ p ∣ D := ⟨hp.dvd_of_dvd_pow, fun h => h.trans (dvd_pow_self _ (by decide : 2 ≠ 0))⟩
    simp only [h]
  | 2 =>
    have h : p^2 ∣ D^2 ↔ p ∣ D :=
      ⟨fun h => hp.dvd_of_dvd_pow ((dvd_pow_self p (by decide : 2 ≠ 0)).trans h),
       fun h => pow_dvd_pow_of_dvd h _⟩
    simp [h]
  | j+3 => simp [hdeg p hp j]

def cost (c : ℕ) (b : ArithmeticFunction ℝ) : ArithmeticFunction ℝ :=
  ⟨fun n => |b n| / (Real.sqrt n * Nat.gcd c n), by simp⟩

theorem cost_mult (c : ℕ) {b : ArithmeticFunction ℝ} (hb : b.IsMultiplicative) :
    (cost c b).IsMultiplicative := by
  refine ⟨by simp [cost,hb.1], ?_⟩
  intro m n h
  change |b (m*n)| / (Real.sqrt (↑(m*n : ℕ)) * Nat.gcd c (m*n)) =
    |b m| / (Real.sqrt m * Nat.gcd c m) * (|b n| / (Real.sqrt n * Nat.gcd c n))
  rw [hb.2 h, abs_mul, Nat.Coprime.gcd_mul c h, Nat.cast_mul, Nat.cast_mul,
      Real.sqrt_mul (by positivity), div_mul_div_comm]
  ring

theorem cost_product (c : ℕ) {b : ArithmeticFunction ℝ} (hb : b.IsMultiplicative)
    (P : Finset ℕ) (hP : ∀ p ∈ P, Nat.Prime p) :
    (∑ d ∈ ((∏ p ∈ P, p)^2).divisors, cost c b d) =
    ∏ p ∈ P, (1 + cost c b p + cost c b (p^2)) := by
  induction P using Finset.induction_on with
  | empty => simp [(cost_mult c hb).1]
  | @insert p P hnot ih =>
    have hp := hP p (mem_insert_self _ _)
    have hs : ∀ q ∈ P, Nat.Prime q := fun q h => hP q (mem_insert_of_mem h)
    have hcop : p.Coprime (∏ q ∈ P, q) := by
      apply Nat.coprime_prod_right_iff.mpr
      intro q hq
      apply hp.coprime_iff_not_dvd.mpr
      intro h
      have he := ((Nat.dvd_prime (hs q hq)).mp h).resolve_left hp.ne_one
      exact hnot (he.symm ▸ hq)
    have hm := (isMultiplicative_zeta.natCast (R := ℝ)).mul (cost_mult c hb)
    rw [prod_insert hnot, mul_pow, ← coe_zeta_mul_apply,
      hm.2 ((hcop.pow_left 2).pow_right 2), coe_zeta_mul_apply, coe_zeta_mul_apply,
      ih hs, prod_insert hnot, Nat.sum_divisors_prime_pow hp]
    simp [sum_range_succ, (cost_mult c hb).1]

#print axioms finite_cut
#print axioms cost_product


def partialSum (a : ArithmeticFunction ℝ) (h : ℤ → ℂ) (N : ℕ) : ℂ :=
  ∑ n ∈ Icc 1 N, (a n : ℂ) * h n

def Sharp (a : ArithmeticFunction ℝ) : Prop :=
  ∀ (c : ℕ), 0 < c → ∀ h : ℤ → ℂ, Function.Periodic h (c : ℤ) →
    (∀ n, ‖h n‖ ≤ 1) → ∀ N : ℕ, 1 ≤ N → ‖partialSum a h N‖ ≤ c * Real.sqrt N

theorem multiples (a : ArithmeticFunction ℝ) (h : ℤ → ℂ) (N d : ℕ) (hd : 0 < d) :
    (∑ n ∈ Icc 1 N, if d ∣ n then (a (n/d) : ℂ) * h n else 0) =
      partialSum a (fun k => h (d*k)) (N/d) := by
  rw [← sum_filter, partialSum]
  symm
  apply sum_bij' (fun k _ => d*k) (fun n _ => n/d)
  · intro k hk
    obtain ⟨hk,hk'⟩ := mem_Icc.mp hk
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos hd hk, (Nat.le_div_iff_mul_le hd).mp hk' |>.trans'
      (le_of_eq (mul_comm d k))⟩,dvd_mul_right d k⟩
  · intro n hn
    obtain ⟨hn,hn'⟩ := mem_filter.mp hn
    obtain ⟨hn,hN⟩ := mem_Icc.mp hn
    exact mem_Icc.mpr ⟨(Nat.le_div_iff_mul_le hd).mpr (by
      rw [one_mul]; exact Nat.le_of_dvd hn hn'), Nat.div_le_div_right hN⟩
  · intro k _
    exact Nat.mul_div_cancel_left _ hd
  · intro n hn
    exact Nat.mul_div_cancel' (mem_filter.mp hn).2
  intro k _
  simp [Nat.mul_div_cancel_left _ hd]

theorem expand (a b : ArithmeticFunction ℝ) (h : ℤ → ℂ) (N D : ℕ) (hD : D ≠ 0) :
    partialSum (cut (fun d => d ∣ D) b * a) h N =
    ∑ d ∈ D.divisors, (b d : ℂ) * partialSum a (fun k => h (d*k)) (N/d) := by
  unfold partialSum
  calc
    _ = ∑ n ∈ Icc 1 N, ∑ d ∈ D.divisors,
          (b d : ℂ) * (if d ∣ n then (a (n/d) : ℂ) * h n else 0) := by
      refine sum_congr rfl fun n hn => ?_
      have hn' : n ≠ 0 := Nat.ne_of_gt (mem_Icc.mp hn).1
      rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal
        (fun d k => cut (fun d => d ∣ D) b d * a k)]
      simp only [Complex.ofReal_sum, sum_mul, cut_apply, ite_mul, zero_mul,
        apply_ite (Complex.ofReal), Complex.ofReal_zero, Complex.ofReal_mul,
        mul_ite, mul_zero, mul_assoc]
      rw [← sum_filter, ← sum_filter]
      congr 1
      ext d
      simp [Nat.mem_divisors, hn', hD, and_comm]
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun d hd => ?_
      rw [← mul_sum, multiples a h N d (Nat.pos_of_mem_divisors hd)]
      rfl

theorem short_bound {a : ArithmeticFunction ℝ} (ha : Sharp a) {c : ℕ} (hc : 0 < c)
    {h : ℤ → ℂ} (hp : Function.Periodic h (c : ℤ)) (hh : ∀ n, ‖h n‖ ≤ 1)
    (N d : ℕ) (hd : 0 < d) :
    ‖partialSum a (fun k => h (d*k)) (N/d)‖ ≤
    (c : ℝ) * Real.sqrt N / (Real.sqrt d * Nat.gcd c d) := by
  have hg : 0 < Nat.gcd c d := Nat.gcd_pos_of_pos_left d hc
  have ht : 0 < c / c.gcd d := Nat.div_pos (Nat.le_of_dvd hc (Nat.gcd_dvd_left c d)) hg
  by_cases hN : N/d = 0
  · rw [hN]
    simp [partialSum]
    positivity
  refine (ha _ ht _ (short_period h hp d) (fun k => hh _) _ (Nat.pos_of_ne_zero hN)).trans ?_
  have hq : (↑(N/d : ℕ) : ℝ) ≤ (N : ℝ) / d := by
    apply (le_div_iff₀ (by positivity : (0:ℝ) < d)).mpr
    exact_mod_cast Nat.div_mul_le_self N d
  rw [Nat.cast_div (Nat.gcd_dvd_left c d) (by positivity : (↑(Nat.gcd c d) : ℝ) ≠ 0)]
  refine (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hq) (by positivity)).trans ?_
  rw [Real.sqrt_div (by positivity), div_mul_div_comm, mul_comm (↑(Nat.gcd c d) : ℝ)]

#print axioms multiples
#print axioms expand
#print axioms short_bound


theorem truncated_bound {a b : ArithmeticFunction ℝ} (ha : a.IsMultiplicative)
    (hb : b.IsMultiplicative) (hi : b*a = 1)
    (hdeg : ∀ p : ℕ, p.Prime → ∀ j : ℕ, b (p^(j+3)) = 0)
    (hs : Sharp a) (P : Finset ℕ) (hP : ∀ p ∈ P, Nat.Prime p)
    {c : ℕ} (hc : 0 < c) {h : ℤ → ℂ} (hp : Function.Periodic h (c : ℤ))
    (hh : ∀ n, ‖h n‖ ≤ 1) (N : ℕ) :
    ‖partialSum (cut (fun n => n.Coprime (∏ p ∈ P, p)) a) h N‖ ≤
      c * Real.sqrt N * ∑ d ∈ ((∏ p ∈ P, p)^2).divisors.filter (fun d => d ≤ N), cost c b d := by
  have hD : (∏ p ∈ P, p)^2 ≠ 0 :=
    pow_ne_zero _ (prod_ne_zero_iff.mpr fun p h => (hP p h).ne_zero)
  rw [← delete _ ha hb hi, finite_cut _ hb hdeg, expand _ _ _ _ _ hD,
    sum_filter, mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun d hd => ?_)
  by_cases hle : d ≤ N
  swap
  · simp [hle, Nat.div_eq_of_lt (lt_of_not_ge hle), partialSum]
  rw [ite_eq_left hle]
  rw [Complex.norm_mul, Complex.norm_real, Real.norm_eq_abs]
  refine (mul_le_mul_of_nonneg_left (short_bound hs hc hp hh N d (Nat.pos_of_mem_divisors hd))
    (abs_nonneg (b d))).trans ?_
  change _ ≤ (c:ℝ) * Real.sqrt N * (|b d| / (Real.sqrt d * Nat.gcd c d))
  exact le_of_eq (by ring)

#print axioms truncated_bound

theorem delete_bound {a b : ArithmeticFunction ℝ} (ha : a.IsMultiplicative)
    (hb : b.IsMultiplicative) (hi : b*a = 1)
    (hdeg : ∀ p : ℕ, p.Prime → ∀ j : ℕ, b (p^(j+3)) = 0)
    (hs : Sharp a) (P : Finset ℕ) (hP : ∀ p ∈ P, Nat.Prime p)
    {c : ℕ} (hc : 0 < c) {h : ℤ → ℂ} (hp : Function.Periodic h (c : ℤ))
    (hh : ∀ n, ‖h n‖ ≤ 1) (N : ℕ) :
    ‖partialSum (cut (fun n => n.Coprime (∏ p ∈ P, p)) a) h N‖ ≤
      c * Real.sqrt N * ∏ p ∈ P, (1 + cost c b p + cost c b (p^2)) := by
  rw [← cost_product c hb P hP]
  refine (truncated_bound ha hb hi hdeg hs P hP hc hp hh N).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun d _ _ => by
    change 0 ≤ |b d| / (Real.sqrt d * Nat.gcd c d)
    positivity
#print axioms delete_bound
end E31.Deletion


