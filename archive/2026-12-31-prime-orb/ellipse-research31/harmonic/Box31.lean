import Mathlib.NumberTheory.ArithmeticFunction.Zeta
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Data.Nat.Cast.Field
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.Intervals

/-! Finite convolution estimates. No Dirichlet series or passage to infinity. -/
noncomputable section
namespace E31.Box
open Finset

def H (f : ArithmeticFunction ℝ) (Y : ℕ) : ℝ := ∑ n ∈ Icc 1 Y, f n / n
def ones : ArithmeticFunction ℝ := ⟨fun n => if n = 0 then 0 else 1, by simp⟩

theorem ones_val {n : ℕ} (h : 1 ≤ n) : ones n = 1 :=
  ite_eq_right (by omega : n ≠ 0)

theorem hyperbola {M : Type*} [AddCommMonoid M] (D Y : ℕ) (w : ℕ → ℕ)
    (hw : ∀ i, 1 ≤ i → 1 ≤ w i) (F : ℕ × ℕ → M) :
    (∑ n ∈ Icc 1 Y, ∑ p ∈ (Icc 1 D ×ˢ Icc 1 Y) with w p.1 * p.2 = n, F p) =
    ∑ i ∈ Icc 1 D, ∑ j ∈ Icc 1 (Y / w i), F (i,j) := by
  rw [sum_fiberwise_eq_sum_filter (Icc 1 D ×ˢ Icc 1 Y) (Icc 1 Y)
    (fun p => w p.1 * p.2), sum_filter, sum_product]
  refine sum_congr rfl fun i hi => ?_
  rw [← sum_filter]
  have hwi := hw i (mem_Icc.mp hi).1
  apply sum_congr _ (fun _ _ => rfl)
  ext j
  simp only [mem_filter, mem_Icc, Nat.le_div_iff_mul_le hwi, mul_comm j (w i)]
  constructor
  · rintro ⟨⟨hj,_⟩,_,h⟩
    exact ⟨hj,h⟩
  · rintro ⟨hj,h⟩
    exact ⟨⟨hj, le_trans (Nat.le_mul_of_pos_left _ hwi) h⟩, Nat.mul_pos hwi hj,h⟩

theorem H_mul (f g : ArithmeticFunction ℝ) (Y : ℕ) :
    H (f*g) Y = ∑ i ∈ Icc 1 Y, f i / i * H g (Y/i) := by
  have h (n : ℕ) (hn : n ∈ Icc 1 Y) :
      (Icc 1 Y ×ˢ Icc 1 Y).filter (fun p => p.1 * p.2 = n) =
        n.divisorsAntidiagonal := by
    have hpos := (mem_Icc.mp hn).1
    have hle := (mem_Icc.mp hn).2
    ext p
    simp only [mem_filter, mem_product, mem_Icc, Nat.mem_divisorsAntidiagonal]
    constructor
    · exact fun he => ⟨he.2, by omega⟩
    · rintro ⟨he,_⟩
      have hp : 0 < p.1 * p.2 := he.symm ▸ hpos
      have ha : 0 < p.1 := Nat.pos_of_ne_zero (left_ne_zero_of_mul (Nat.ne_of_gt hp))
      have hb : 0 < p.2 := Nat.pos_of_ne_zero (right_ne_zero_of_mul (Nat.ne_of_gt hp))
      exact ⟨⟨⟨ha, (Nat.le_mul_of_pos_right _ hb).trans (he.le.trans hle)⟩,
        hb, (Nat.le_mul_of_pos_left _ ha).trans (he.le.trans hle)⟩, he⟩
  let F := fun p : ℕ × ℕ => f p.1 / p.1 * (g p.2 / p.2)
  calc
    H (f*g) Y = ∑ n ∈ Icc 1 Y, ∑ p ∈ (Icc 1 Y ×ˢ Icc 1 Y) with p.1*p.2 = n, F p := by
      unfold H
      refine sum_congr rfl fun n hn => ?_
      rw [ArithmeticFunction.mul_apply, div_eq_mul_inv, sum_mul, h n hn]
      refine sum_congr rfl fun p hp => ?_
      dsimp only [F]
      rw [← div_eq_mul_inv, div_mul_div_comm, ← Nat.cast_mul, (Nat.mem_divisorsAntidiagonal.mp hp).1]
    _ = _ := by
      rw [hyperbola Y Y (fun i => i) (fun _ h => h) F]
      simp only [H, mul_sum, F]

theorem H_nonneg {f : ArithmeticFunction ℝ} (hf : ∀ n, 0 ≤ f n) (Y : ℕ) : 0 ≤ H f Y :=
  sum_nonneg fun n _ => div_nonneg (hf n) (Nat.cast_nonneg _)

theorem mul_nonneg_coeff {f g : ArithmeticFunction ℝ} (hf : ∀ n, 0 ≤ f n)
    (hg : ∀ n, 0 ≤ g n) (n : ℕ) : 0 ≤ (f*g) n := by
  rw [ArithmeticFunction.mul_apply]
  exact sum_nonneg fun p _ => mul_nonneg (hf _) (hg _)

theorem H_mono {f : ArithmeticFunction ℝ} (hf : ∀ n, 0 ≤ f n)
    {Y Z : ℕ} (h : Y ≤ Z) : H f Y ≤ H f Z :=
  sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_right h)
    (fun n _ _ => div_nonneg (hf n) (Nat.cast_nonneg _))

theorem box {f g : ArithmeticFunction ℝ} (hf : ∀ n, 0 ≤ f n) (hg : ∀ n, 0 ≤ g n)
    (D E : ℕ) (hE : 1 ≤ E) : H f D * H g E ≤ H (f*g) (D*E) := by
  rw [H_mul, show H f D = ∑ i ∈ Icc 1 D, f i / i from rfl, sum_mul]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
    (Icc_subset_Icc_right (Nat.le_mul_of_pos_right D hE))
    (fun i _ _ => mul_nonneg (div_nonneg (hf i) (Nat.cast_nonneg _)) (H_nonneg hg _)))
  refine sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (H_mono hg ?_)
    (div_nonneg (hf i) (Nat.cast_nonneg _))
  rw [Nat.le_div_iff_mul_le (mem_Icc.mp hi).1, mul_comm E]
  exact Nat.mul_le_mul_right _ (mem_Icc.mp hi).2

theorem sandwich {f g r : ArithmeticFunction ℝ} (hf : ∀ n, 0 ≤ f n)
    {C : ℝ} (hg : ∀ Y, H g Y ≤ C * H r Y) (Y : ℕ) :
    H (f*g) Y ≤ C * H (f*r) Y := by
  rw [H_mul, H_mul, mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [mul_left_comm C]
  exact mul_le_mul_of_nonneg_left (hg _) (div_nonneg (hf i) (Nat.cast_nonneg _))

theorem cube_box {u m a : ArithmeticFunction ℝ} (hu : ∀ n, 0 ≤ u n)
    (hm : ∀ n, 0 ≤ m n) (hcube : ∀ n : ℕ, (u*u*u) n ≤ (m*m*a) n)
    (ha : ∀ Y, H a Y ≤ 1) {C : ℝ} (hC : 0 ≤ C)
    (hmass : ∀ Y, H m Y ≤ C * H ones Y) {D : ℕ} (hD : 1 ≤ D) :
    H u D ^ 3 ≤ C ^ 2 * H (ones*ones) (D^3) := by
  have ho (n : ℕ) : 0 ≤ ones n := by
    change (0 : ℝ) ≤ if n = 0 then 0 else 1
    split <;> norm_num
  calc
    H u D ^ 3 ≤ H (u*u) (D*D) * H u D := by
      rw [pow_succ, sq]
      exact mul_le_mul_of_nonneg_right (box hu hu D D hD) (H_nonneg hu _)
    _ ≤ H (u*u*u) (D^3) := by
      rw [pow_succ, sq]
      exact box (mul_nonneg_coeff hu hu) hu _ D hD
    _ ≤ H (m*m*a) (D^3) := sum_le_sum fun n _ =>
      div_le_div_of_nonneg_right (hcube n) (Nat.cast_nonneg _)
    _ ≤ H (m*m) (D^3) := by
      rw [H_mul (m*m)]
      exact sum_le_sum fun n _ => mul_le_of_le_one_right
        (div_nonneg (mul_nonneg_coeff hm hm n) (Nat.cast_nonneg _)) (ha _)
    _ ≤ C * H (m*ones) (D^3) := sandwich hm hmass _
    _ ≤ C ^ 2 * H (ones*ones) (D^3) := by
      rw [mul_comm m, sq, mul_assoc]
      exact mul_le_mul_of_nonneg_left (sandwich ho hmass _) hC

#print axioms H_mul
#print axioms cube_box


open Real (log)

theorem log_step {n : ℕ} (hn : 1 ≤ n) :
    1 / ((n + 1 : ℕ) : ℝ) ≤ log ((n+1 : ℕ) : ℝ) - log (n : ℝ) := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have h := Real.one_sub_inv_le_log_of_pos (show 0 < ((n+1 : ℕ) : ℝ) / n by positivity)
  rw [Real.log_div (by positivity) hn'.ne', inv_div] at h
  refine le_trans (le_of_eq ?_) h
  push_cast
  field_simp
  ring

theorem H_ones {Y : ℕ} (hY : 1 ≤ Y) : H ones Y ≤ 1 + log Y := by
  induction Y, hY using Nat.le_induction with
  | base => simp [H, ones_val]
  | succ n hn ih =>
    unfold H at *
    rw [sum_Icc_succ_top (by omega), ones_val (by omega)]
    linarith [log_step hn]

theorem log_triangle {A : ℝ} {Y : ℕ} (hY : 1 ≤ Y) (hA : log Y ≤ A) :
    (∑ n ∈ Icc 1 Y, (A - log n) / n) ≤ A + A * log Y - (log Y)^2 / 2 := by
  induction Y, hY using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    have hle : log (n : ℝ) ≤ log ((n+1 : ℕ) : ℝ) :=
      Real.log_le_log (by exact_mod_cast hn) (by exact_mod_cast Nat.le_succ n)
    rw [sum_Icc_succ_top (by omega), div_eq_mul_one_div]
    have hstep := mul_le_mul_of_nonneg_left (log_step hn) (sub_nonneg.mpr hA)
    nlinarith [ih (hle.trans hA), sq_nonneg (log ((n+1 : ℕ) : ℝ) - log n)]

theorem H_ones_sq {Y : ℕ} (hY : 1 ≤ Y) :
    H (ones*ones) Y ≤ 1 + 2*log Y + (log Y)^2/2 := by
  rw [H_mul]
  calc
    _ ≤ ∑ n ∈ Icc 1 Y, (1 + log Y - log n) / n := by
      refine sum_le_sum fun n hn => ?_
      obtain ⟨hn1, hnY⟩ := mem_Icc.mp hn
      have hq : 1 ≤ Y/n := by rw [Nat.le_div_iff_mul_le hn1, one_mul]; exact hnY
      have hn' : 0 < (n : ℝ) := by exact_mod_cast hn1
      have hY' : 0 < (Y : ℝ) := by exact_mod_cast hY
      have hlog : log ((Y/n : ℕ) : ℝ) ≤ log ((Y : ℝ)/n) := by
        apply Real.log_le_log (by exact_mod_cast hq)
        rw [le_div_iff₀ hn']
        exact_mod_cast Nat.div_mul_le_self Y n
      rw [Real.log_div hY'.ne' hn'.ne'] at hlog
      rw [ones_val hn1, one_div, ← div_eq_inv_mul]
      exact div_le_div_of_nonneg_right (by linarith [H_ones hq]) hn'.le
    _ ≤ _ := by
      refine le_trans (log_triangle (A := 1 + log Y) hY (by linarith)) ?_
      exact le_of_eq (by ring)

theorem explicit_cube {u m a : ArithmeticFunction ℝ} (hu : ∀ n, 0 ≤ u n)
    (hm : ∀ n, 0 ≤ m n) (hcube : ∀ n : ℕ, (u*u*u) n ≤ (m*m*a) n)
    (ha : ∀ Y, H a Y ≤ 1) {C : ℝ} (hC : 0 ≤ C)
    (hmass : ∀ Y, H m Y ≤ C * H ones Y) {D : ℕ} (hD : 1 ≤ D) :
    H u D ^ 3 ≤ C ^ 2 * (1 + 6*log D + 9/2*(log D)^2) := by
  refine (cube_box hu hm hcube ha hC hmass hD).trans (mul_le_mul_of_nonneg_left
    ((H_ones_sq (Y := D^3) (by exact Nat.one_le_pow 3 D hD)).trans ?_) (sq_nonneg _))
  rw [Nat.cast_pow, Real.log_pow]
  norm_num
  exact le_of_eq (by ring)

#print axioms H_ones_sq
#print axioms explicit_cube

/-- Square-divisor convolution, with no appeal to the ideal interpretation. -/
def q (b a : ArithmeticFunction ℝ) (n : ℕ) : ℝ :=
  ∑ d ∈ Icc 1 n with d^2 ∣ n, b d * a (n / d^2)

def W (f : ℕ → ℝ) (h : ℤ → ℂ) (Y : ℕ) : ℂ :=
  ∑ n ∈ Icc 1 Y, (f n : ℂ) * h n

theorem W_q (b a : ArithmeticFunction ℝ) (h : ℤ → ℂ) (Y D : ℕ)
    (hD : Y < (D+1)^2) :
    W (q b a) h Y =
    ∑ d ∈ Icc 1 D, (b d : ℂ) * W a (fun k => h (((d^2 : ℕ) : ℤ)*k)) (Y/d^2) := by
  let F := fun p : ℕ × ℕ => (b p.1 : ℂ) *
    ((a p.2 : ℂ) * h (((p.1^2 : ℕ) : ℤ)*p.2))
  have hi (n : ℕ) (hn : n ∈ Icc 1 Y) :
      (q b a n : ℂ) * h n =
        ∑ p ∈ (Icc 1 D ×ˢ Icc 1 Y) with p.1^2*p.2 = n, F p := by
    obtain ⟨hn1, hnY⟩ := mem_Icc.mp hn
    unfold q
    rw [Complex.ofReal_sum, sum_mul]
    refine sum_bij (fun d _ => (d, n/d^2)) ?_ ?_ ?_ ?_
    · intro d hd
      obtain ⟨hd',hdvd⟩ := mem_filter.mp hd
      have hd1 := (mem_Icc.mp hd').1
      have hd2 := Nat.le_of_dvd hn1 hdvd
      have hdD : d ≤ D := by
        by_contra! h
        exact (not_le.mpr hD) ((Nat.pow_le_pow_left h 2).trans (hd2.trans hnY))
      have hq : 1 ≤ n / d^2 := by
        rw [Nat.le_div_iff_mul_le (Nat.one_le_pow 2 d hd1), one_mul]
        exact hd2
      exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_Icc.mpr ⟨hd1,hdD⟩,
        mem_Icc.mpr ⟨hq,(Nat.div_le_self _ _).trans hnY⟩⟩,Nat.mul_div_cancel' hdvd⟩
    · exact fun _ _ _ _ he => congrArg Prod.fst he
    · rintro ⟨d,k⟩ hp
      obtain ⟨hp',he⟩ := mem_filter.mp hp
      have hd := (mem_Icc.mp (mem_product.mp hp').1).1
      change d^2*k = n at he
      have hdvd : d^2 ∣ n := ⟨k, he.symm⟩
      have hdn := (Nat.le_self_pow (by decide : 2 ≠ 0) d).trans (Nat.le_of_dvd hn1 hdvd)
      refine ⟨d, mem_filter.mpr ⟨mem_Icc.mpr ⟨hd,hdn⟩,hdvd⟩,?_⟩
      rw [← he, Nat.mul_div_cancel_left _ (Nat.one_le_pow 2 d hd)]
    · intro d hd
      have hdvd := (mem_filter.mp hd).2
      dsimp only [F]
      rw [← Nat.cast_mul, Nat.mul_div_cancel' hdvd, Complex.ofReal_mul, mul_assoc]
  unfold W
  rw [sum_congr rfl hi, hyperbola D Y (fun i => i^2)
    (fun i hi => Nat.one_le_pow 2 i hi) F]
  simp only [F, mul_sum]

def PeriodicBound (a : ArithmeticFunction ℝ) : Prop :=
  ∀ (c Y : ℕ), 0 < c → 1 ≤ Y → ∀ h : ℤ → ℂ, Function.Periodic h (c : ℤ) →
    (∀ k, ‖h k‖ ≤ 1) → ‖W a h Y‖ ≤ c * Real.sqrt Y

/-- Same period reduction as Deletion31.short_period. -/
private theorem period_dilate (h : ℤ → ℂ) {c : ℕ} (hh : Function.Periodic h (c : ℤ)) (d : ℕ) :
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

theorem W_q_reduced {a : ArithmeticFunction ℝ} (b : ArithmeticFunction ℝ)
    (hper : PeriodicBound a) {c Y D : ℕ} (hc : 0 < c)
    (hlo : D^2 ≤ Y) (hhi : Y < (D+1)^2) (h : ℤ → ℂ)
    (hh : Function.Periodic h (c : ℤ)) (hnorm : ∀ k, ‖h k‖ ≤ 1) :
    ‖W (q b a) h Y‖ ≤ c * Real.sqrt Y *
      ∑ d ∈ Icc 1 D, |b d| / (d * (c.gcd (d^2) : ℝ)) := by
  rw [W_q b a h Y D hhi, mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun d hd => ?_)
  obtain ⟨hd1, hdD⟩ := mem_Icc.mp hd
  have hd2 := Nat.one_le_pow 2 d hd1
  have hq : 1 ≤ Y / d^2 := by
    rw [Nat.le_div_iff_mul_le hd2, one_mul]
    exact (Nat.pow_le_pow_left hdD 2).trans hlo
  have hg := Nat.gcd_pos_of_pos_left (d^2) hc
  have hshort := Nat.div_pos (Nat.le_of_dvd hc (Nat.gcd_dvd_left c (d^2))) hg
  have hsqrt : Real.sqrt ((Y/d^2 : ℕ) : ℝ) ≤ Real.sqrt Y / d := by
    rw [← Real.sqrt_sq (Nat.cast_nonneg d), ← Real.sqrt_div (Nat.cast_nonneg Y)]
    apply Real.sqrt_le_sqrt
    rw [le_div_iff₀ (by positivity : 0 < (d:ℝ)^2)]
    exact_mod_cast Nat.div_mul_le_self Y (d^2)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  refine (mul_le_mul_of_nonneg_left (hper _ _ hshort hq _ (period_dilate h hh (d^2))
    (fun _ => hnorm _)) (abs_nonneg (b d))).trans ?_
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsqrt (Nat.cast_nonneg _))
    (abs_nonneg (b d))).trans ?_
  rw [Nat.cast_div (Nat.gcd_dvd_left c (d^2)) (by exact_mod_cast hg.ne' :
    (c.gcd (d^2) : ℝ) ≠ 0)]
  exact le_of_eq (by ring)

#print axioms W_q_reduced

theorem W_q_cube {a b u m : ArithmeticFunction ℝ} (hu : ∀ n, u n = |b n|)
    (hm : ∀ n, 0 ≤ m n) (hcube : ∀ n : ℕ, (u*u*u) n ≤ (m*m*a) n)
    (ha : ∀ Y, H a Y ≤ 1) {C : ℝ} (hC : 0 ≤ C)
    (hmass : ∀ Y, H m Y ≤ C * H ones Y) (hper : PeriodicBound a)
    {c Y D : ℕ} (hc : 0 < c) (hD : 1 ≤ D)
    (hlo : D^2 ≤ Y) (hhi : Y < (D+1)^2) (h : ℤ → ℂ)
    (hh : Function.Periodic h (c : ℤ)) (hnorm : ∀ k, ‖h k‖ ≤ 1) :
    ‖W (q b a) h Y‖ ^ 3 ≤ (c * Real.sqrt Y) ^ 3 *
      (C^2 * (1 + 6*log D + 9/2*(log D)^2)) := by
  have hub (n : ℕ) : 0 ≤ u n := by rw [hu]; exact abs_nonneg _
  have hW : ‖W (q b a) h Y‖ ≤ c * Real.sqrt Y * H u D := by
    refine (W_q_reduced b hper hc hlo hhi h hh hnorm).trans
      (mul_le_mul_of_nonneg_left (sum_le_sum fun d hd => ?_) (by positivity))
    rw [hu]
    have hd1 := (mem_Icc.mp hd).1
    refine div_le_div_of_nonneg_left (abs_nonneg _) (by exact_mod_cast hd1) ?_
    exact le_mul_of_one_le_right (Nat.cast_nonneg _) (by
      exact_mod_cast (Nat.gcd_pos_of_pos_left (d^2) hc : 1 ≤ c.gcd (d^2)))
  refine (pow_le_pow_left₀ (norm_nonneg _) hW 3).trans ?_
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_left (explicit_cube hub hm hcube ha hC hmass hD) (by positivity)

#print axioms W_q_cube

theorem mass_eps {ε : ArithmeticFunction ℝ} {C : ℝ} (he : ∀ Y, H ε Y ≤ C) (Y : ℕ) :
    H (ones * ε) Y ≤ C * H ones Y := by
  rw [H_mul, mul_comm C, show H ones Y = ∑ n ∈ Icc 1 Y, ones n / n from rfl, sum_mul]
  refine sum_le_sum fun n hn => mul_le_mul_of_nonneg_left (he _) ?_
  rw [ones_val (mem_Icc.mp hn).1]
  positivity

#print axioms mass_eps
#print axioms W_q
#print axioms sandwich
#print axioms box
end E31.Box



