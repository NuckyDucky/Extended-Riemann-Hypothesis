import Mathlib.Algebra.BigOperators.Module
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Push
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.SpecialFunctions.Pow.Complex

noncomputable section


namespace OrbContinuous.Moments
open Finset

def block (f : ℕ → ℂ) (a n : ℕ) := ∑ j ∈ range n, f (a+j)

/-- Maximum over the dyadic subdivision of [a,a+2^d). -/
def peak (f : ℕ → ℂ) (a : ℕ) : ℕ → ℝ
  | 0 => ‖block f a 1‖
  | d+1 => max ‖block f a (2^(d+1))‖ (max (peak f a d) (peak f (a+2^d) d))

theorem top (f : ℕ → ℂ) (a d : ℕ) : ‖block f a (2^d)‖ ≤ peak f a d := by
  cases d with
  | zero => simp [peak]
  | succ d => exact le_max_left _ _

theorem nonneg (f : ℕ → ℂ) (a d : ℕ) : 0 ≤ peak f a d :=
  (norm_nonneg _).trans (top f a d)

/-- Each prefix consists of at most one block from each level. -/
theorem prefix_bound (f : ℕ → ℂ) (a d m : ℕ) (hm : m ≤ 2^d) :
    ‖block f a m‖ ≤ ((d:ℝ)+1) * peak f a d := by
  induction d generalizing a m with
  | zero =>
    rw [pow_zero] at hm
    interval_cases m <;> simp [block, peak]
  | succ d ih =>
    have L : peak f a d ≤ peak f a (d+1) :=
      (le_max_left _ _).trans (le_max_right _ _)
    have R : peak f (a+2^d) d ≤ peak f a (d+1) :=
      (le_max_right _ _).trans (le_max_right _ _)
    rw [Nat.cast_succ]
    by_cases h : m ≤ 2^d
    · exact (ih a m h).trans (mul_le_mul (by linarith) L (nonneg _ _ _) (by positivity))
    · have he : block f a m = block f a (2^d) + block f (a+2^d) (m-2^d) := by
        conv => lhs; rw [← Nat.add_sub_of_le (le_of_not_ge h)]
        simp only [block, sum_range_add, add_assoc]
      rw [pow_succ] at hm
      rw [he]
      refine (norm_add_le _ _).trans ?_
      have ht := (top f a d).trans L
      have hs := (ih (a+2^d) (m-2^d) (by omega)).trans
        (mul_le_mul_of_nonneg_left R (by positivity))
      linarith

variable {ι : Type*} (T : Finset ι) (F : ι → ℕ → ℂ)
def cost (p a d : ℕ) := ∑ i ∈ T, ‖block (F i) a (2^d)‖^p

theorem peak_cost {p k D : ℕ} (_hp : 0 < p) (hk : 0 < k) {A : ℝ} (ha : 0 ≤ A)
    (h : ∀ d ≤ D, ∀ a : ℕ, a + 2^d ≤ 2^D → cost T F p a d ≤ A * ((2:ℝ)^d)^k)
    (a d : ℕ) (hd : d ≤ D) (ha' : a + 2^d ≤ 2^D) :
    ∑ i ∈ T, (peak (F i) a d)^p ≤ ((d:ℝ)+1)*A*((2:ℝ)^d)^k := by
  induction d generalizing a with
  | zero => simpa [cost,peak] using h 0 hd a ha'
  | succ d ih =>
    have htop := h (d+1) hd a ha'
    rw [pow_succ] at ha'
    have hl := ih a (by omega) (by omega)
    have hr := ih (a+2^d) (by omega) (by omega)
    have hm {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) : max x y ^ p ≤ x^p+y^p := by
      rcases le_total x y with hh|hh
      · rw [max_eq_right hh]; exact le_add_of_nonneg_left (by positivity)
      · rw [max_eq_left hh]; exact le_add_of_nonneg_right (by positivity)
    calc
      _ ≤ ∑ i ∈ T, (‖block (F i) a (2^(d+1))‖^p +
          ((peak (F i) a d)^p + (peak (F i) (a+2^d) d)^p)) := by
        apply sum_le_sum
        intro i _
        rw [peak]
        exact (hm (norm_nonneg _) (le_max_of_le_left (nonneg _ _ _))).trans
          (add_le_add le_rfl (hm (nonneg _ _ _) (nonneg _ _ _)))
      _ ≤ _ := by
        rw [sum_add_distrib, sum_add_distrib]
        unfold cost at htop
        have hpow : (2:ℝ) ≤ 2^k := by
          simpa using (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hk)
        have hb := mul_le_mul_of_nonneg_left hpow
          (show 0 ≤ ((d:ℝ)+1)*A*((2:ℝ)^d)^k by positivity)
        rw [Nat.cast_succ]
        rw [pow_succ (2:ℝ), mul_pow] at htop ⊢
        linarith

/-- Arbitrary intervals can be selected independently for each multiset index. -/
theorem maximal {p k D : ℕ} (hp : 0 < p) (hk : 0 < k) {A : ℝ} (ha : 0 ≤ A)
    (h : ∀ d ≤ D, ∀ a : ℕ, a + 2^d ≤ 2^D → cost T F p a d ≤ A * ((2:ℝ)^d)^k)
    (l r : ι → ℕ) (hl : ∀ i ∈ T, l i ≤ r i) (hr : ∀ i ∈ T, r i ≤ 2^D) :
    ∑ i ∈ T, ‖∑ j ∈ Ico (l i) (r i), F i j‖^p ≤
      (2*((D:ℝ)+1))^p * (((D:ℝ)+1)*A*((2:ℝ)^D)^k) := by
  have hpeak := peak_cost T F hp hk ha h 0 D le_rfl (by simp)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hpeak (by positivity))
  rw [mul_sum]
  apply sum_le_sum
  intro i hi
  rw [sum_Ico_eq_sub _ (hl i hi), ← mul_pow]
  apply pow_le_pow_left₀ (norm_nonneg _)
  have hb := prefix_bound (F i) 0 D (r i) (hr i hi)
  have hc := prefix_bound (F i) 0 D (l i) ((hl i hi).trans (hr i hi))
  simp only [block, zero_add] at hb hc
  exact (norm_sub_le _ _).trans (by linarith)

#print axioms prefix_bound
#print axioms peak_cost
#print axioms maximal

def variation (w : ℕ → ℂ) (n : ℕ) := ‖w (n-1)‖ +
  ∑ j ∈ range (n-1), ‖w (j+1) - w j‖

/-- Abel summation applies separately to every choice of b. -/
theorem abel (f w : ℕ → ℂ) (n : ℕ) (B : ℝ)
    (hb : ∀ m ≤ n, ‖∑ j ∈ range m, f j‖ ≤ B) :
    ‖∑ j ∈ range n, w j * f j‖ ≤ variation w n * B := by
  have e := Finset.sum_range_by_parts w f n
  simp only [smul_eq_mul] at e
  rw [e, variation, add_mul, sum_mul]
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hb _ le_rfl) (norm_nonneg _)
  · refine (norm_sum_le _ _).trans (sum_le_sum ?_)
    intro i hi
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hb _ (by have := mem_range.mp hi; omega)) (norm_nonneg _)

/-- A finite, quantitative version of the first moment transfer of §62.2.
A multiset may be represented by arbitrary distinct indices with repeated
frequencies. The amplitude family can depend on both the index and b. -/
theorem plain {p k D : ℕ} (hp : 0 < p) (hk : 0 < k) {A : ℝ} (ha : 0 ≤ A)
    (h : ∀ d ≤ D, ∀ a : ℕ, a + 2^d ≤ 2^D → cost T F p a d ≤ A * ((2:ℝ)^d)^k)
    {β : Type*} [Nonempty β] (w : ι → β → ℕ → ℂ) {V M : ℝ} (hv : 0 ≤ V) (hm : 0 < M)
    (hw : ∀ i ∈ T, ∀ b, variation (w i b) (2^D) ≤ V) :
    ∑ i ∈ T, (⨆ b, ‖∑ j ∈ range (2^D), w i b j * F i j‖ / M)^p ≤
      (V*((D:ℝ)+1)/M)^p * (((D:ℝ)+1)*A*((2:ℝ)^D)^k) := by
  have hpeak := peak_cost T F hp hk ha h 0 D le_rfl (by simp)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hpeak (by positivity))
  rw [mul_sum]
  apply sum_le_sum
  intro i hi
  let val : β → ℝ := fun b => ‖∑ j ∈ range (2^D), w i b j * F i j‖ / M
  have hn := nonneg (F i) 0 D
  have upper (b : β) : val b ≤ V*((D:ℝ)+1)/M * peak (F i) 0 D := by
    have hb (m : ℕ) (h : m ≤ 2^D) :
        ‖∑ j ∈ range m, F i j‖ ≤ ((D:ℝ)+1) * peak (F i) 0 D := by
      simpa only [block, zero_add] using prefix_bound (F i) 0 D m h
    have bound := (abel (F i) (w i b) (2^D) _ hb).trans
      (mul_le_mul_of_nonneg_right (hw i hi b) (by positivity))
    unfold val
    rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hm, mul_assoc]
    exact bound
  have hb : BddAbove (Set.range val) := ⟨_, Set.forall_mem_range.mpr upper⟩
  obtain ⟨b⟩ := ‹Nonempty β›
  have h₀ : 0 ≤ iSup val := le_trans (show 0 ≤ val b by unfold val; positivity) (le_ciSup hb b)
  rw [← mul_pow]
  exact pow_le_pow_left₀ h₀ (ciSup_le upper) _

/-- Last dual block estimate, including the stationary-phase remainder. -/
theorem dual_fourth (K P : ι → ℝ) (A V M : ℝ) (ha : 0 ≤ A) (hv : 0 < V)
    (hm : 1 ≤ M) (hvm : V ≤ M^2)
    (hc : (T.card : ℝ) ≤ A*V)
    (hp : ∑ i ∈ T, P i ^ 4 ≤ A * (V+(V/M)^2) * (V/M)^2)
    (h : ∀ i ∈ T, |K i| ≤ P i / Real.sqrt V + 1/M) :
    ∑ i ∈ T, K i ^ 4 ≤ 24*A*V/M^2 := by
  have hm' : 0 < M := by linarith
  have hs : Real.sqrt V ^ 4 = V^2 := by rw [show 4 = 2*2 by decide, pow_mul, Real.sq_sqrt hv.le]
  calc
    _ ≤ ∑ i ∈ T, 8 * (P i^4 / V^2 + 1/M^4) := by
      apply sum_le_sum
      intro i hi
      have hpow := pow_le_pow_left₀ (abs_nonneg _) (h i hi) 4
      rw [show |K i|^4 = K i^4 by rw [← abs_pow, abs_of_nonneg (by positivity)]] at hpow
      refine hpow.trans ?_
      have h₁ := sq_nonneg ((P i / Real.sqrt V - 1/M) * (P i / Real.sqrt V + 1/M))
      have h₂ := sq_nonneg ((P i / Real.sqrt V - 1/M)^2)
      rw [← hs, ← div_pow, show 1/M^4 = (1/M)^4 by rw [div_pow, one_pow]]
      linarith
    _ ≤ _ := by
      rw [← mul_sum, sum_add_distrib, show (∑ i ∈ T, P i^4 / V^2) = (∑ i ∈ T, P i^4) / V^2 by simp_rw [div_eq_mul_inv, sum_mul], sum_const, nsmul_eq_mul]
      have hv' : (V/M)^2 ≤ V := by
        rw [div_pow, div_le_iff₀ (by positivity)]
        nlinarith
      have h₁ : (∑ i ∈ T, P i ^ 4)/V^2 ≤ 2*A*V/M^2 := by
        refine (div_le_div_of_nonneg_right hp (by positivity)).trans ?_
        calc
          _ ≤ A * (V+V) * (V/M)^2 / V^2 := by gcongr
          _ = _ := by field_simp; ring
      have h₂ : (T.card:ℝ) * (1/M^4) ≤ A*V/M^2 := by
        rw [← mul_div_assoc, mul_one]
        exact (div_le_div_of_nonneg_right hc (by positivity)).trans
          (div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_right₀ hm (by decide)))
      simp only [div_eq_mul_inv] at h₁ h₂ ⊢
      linarith

#print axioms abel
#print axioms plain
#print axioms dual_fourth
end OrbContinuous.Moments


namespace OrbContinuous.Exponents

def left (t d v : ℝ) := t-d-(2-5*t/2)*v
def right (t d v : ℝ) := (t-2*d)/4+(7*(5*t/2)/4-2)*v
def cut (t d : ℝ) := (t-2*d)*(2-5*t/2)+(7*(5*t/2)-8)*(t-d)
def root : ℝ := (73+Real.sqrt 1489)/240

/-- A margin independent of v, without a compactness argument. -/
theorem line_bound {t : ℝ} (ht : 16/35 < t) (ht' : t ≤ 1/2) (d v : ℝ) :
    min (left t d v) (right t d v) ≤ cut t d / (3*(5*t/2)) := by
  rw [le_div_iff₀ (by linarith)]
  have h₁ := mul_le_mul_of_nonneg_left (min_le_left (left t d v) (right t d v))
    (by linarith : 0 ≤ 7*(5*t/2)-8)
  have h₂ := mul_le_mul_of_nonneg_left (min_le_right (left t d v) (right t d v))
    (by linarith : 0 ≤ 4*(2-5*t/2))
  unfold left right cut at *
  linarith

theorem explicit (v : ℝ) :
    min (left (6/13) (1/4) v) (right (6/13) (1/4) v) ≤ -11/2340 ∧
    left (6/13) (1/4) (23/90) = -11/2340 ∧ right (6/13) (1/4) (23/90) = -11/2340 ∧
    4 * (11/2340:ℝ) > 1/60 := by
  have h := line_bound (t:=6/13) (by norm_num) (by norm_num) (1/4) v
  refine ⟨h.trans ?_, ?_, ?_, ?_⟩ <;> norm_num [cut,left,right]

theorem root_range : 16/35 < root ∧ root < 1/2 := by
  unfold root
  have h := Real.sq_sqrt (show (0:ℝ) ≤ 1489 by norm_num)
  have hn := Real.sqrt_nonneg 1489
  constructor <;> nlinarith

theorem fourth {t : ℝ} (ht : 16/35 < t) (ht' : t < root) :
    cut t (1/4) < 0 ∧ ∃ c > (0:ℝ), ∀ v, min (left t (1/4) v) (right t (1/4) v) ≤ -c := by
  have hr : 120*root^2-73*root+8 = 0 := by
    unfold root
    linarith [Real.sq_sqrt (show (0:ℝ) ≤ 1489 by norm_num)]
  have hcut : cut t (1/4) < 0 := by
    unfold cut
    linarith [mul_pos (sub_pos.mpr ht') (show 0 < 120*(root+t)-73 by linarith)]
  refine ⟨hcut,-(cut t (1/4) / (3*(5*t/2))), neg_pos.mpr
    (div_neg_of_neg_of_pos hcut (by linarith)), ?_⟩
  intro v
  rw [neg_neg]
  exact line_bound ht (ht'.trans root_range.2).le _ _

theorem third {t : ℝ} (ht : 16/35 < t) (ht' : t < 1/2) :
    cut t (1/3) < 0 ∧ ∃ c > (0:ℝ), ∀ v, min (left t (1/3) v) (right t (1/3) v) ≤ -c := by
  have hcut : cut t (1/3) < 0 := by
    unfold cut
    linarith [mul_pos (sub_pos.mpr ht') (show 0 < 90*t-16 by linarith)]
  refine ⟨hcut,-(cut t (1/3) / (3*(5*t/2))),neg_pos.mpr
    (div_neg_of_neg_of_pos hcut (by linarith)), ?_⟩
  intro v
  rw [neg_neg]
  exact line_bound ht ht'.le _ _

/-- Choosing a positive amount of slack works also at the equality case
of the real-power constraint of Corollary 63.1. -/
theorem powers (s ε : ℝ) (k : ℕ) (hs : 2 ≤ s) (hk : 2 ≤ k)
    (he : 0 < ε) (h : 8*s/5 ≤ 4*k-1) :
    let t₀ := 8*(k:ℝ)/(5*(4*k-1))
    ∃ t : ℝ, 0 < t ∧ t < t₀ ∧ t₀ ≤ k/s ∧ 1-t < 1-t₀+ε ∧
      (2-1/(2*k))*(5*t/2) < 2 := by
  have hk' : (2:ℝ) ≤ k := by exact_mod_cast hk
  let t₀ := 8*(k:ℝ)/(5*(4*k-1))
  have hd : 0 < 5*((4:ℝ)*k-1) := by linarith
  have ht : 0 < t₀ := div_pos (by linarith) hd
  have ha : t₀ ≤ k/s := by
    unfold t₀
    rw [div_le_div_iff₀ hd (by linarith)]
    linarith [mul_le_mul_of_nonneg_left h (by linarith : (0:ℝ) ≤ k)]
  obtain ⟨t,h₁,h₂⟩ := exists_between (show max 0 (t₀-ε) < t₀ by rw [max_lt_iff]; exact ⟨ht,by linarith⟩)
  obtain ⟨hh,h₃⟩ := max_lt_iff.mp h₁
  refine ⟨t,hh,h₂,ha,show 1-t < 1-t₀+ε by linarith,?_⟩
  have ht' := (lt_div_iff₀ hd).mp h₂
  have hk'' : 0 < (k:ℝ) := by linarith
  field_simp
  linarith

#print axioms line_bound
#print axioms explicit
#print axioms root_range
#print axioms fourth
#print axioms third
#print axioms powers
end OrbContinuous.Exponents


namespace OrbContinuous.Variation
open Finset

def major (J K : ℕ) (ε L H : ℝ) (j : ℕ) : ℝ :=
  3*ε*(1/2:ℝ)^j + (if j < K then L else 0) +
    (if J < j then L*H*(1/2:ℝ)^j else 0)

def budget (J K : ℕ) (ε L H : ℝ) := 6*ε + K*L + L*H*(1/2:ℝ)^J

variable {J K : ℕ} {ε L H : ℝ}

theorem major_sum (he : 0 ≤ ε) (hl : 0 ≤ L) (hh : 0 ≤ H) (N : ℕ) :
    ∑ j ∈ range N, major J K ε L H j ≤ budget J K ε L H := by
  have h₁ : (∑ j ∈ range N, 3*ε*(1/2:ℝ)^j) ≤ 6*ε := by
    rw [← mul_sum]
    linarith [mul_le_mul_of_nonneg_left (sum_geometric_two_le N) he]
  have h₂ : (∑ j ∈ range N, if j < K then L else 0) ≤ K*L := by
    rw [← sum_filter]
    have heq : (range N).filter (fun j => j < K) = range (min N K) := by
      ext j; simp
    rw [heq, sum_const, card_range, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast min_le_right N K) hl
  have h₃ : (∑ j ∈ range N, if J < j then L*H*(1/2:ℝ)^j else 0) ≤ L*H*(1/2:ℝ)^J := by
    let f (j : ℕ) := if J < j then L*H*(1/2:ℝ)^j else 0
    have hf (j : ℕ) : 0 ≤ f j := by unfold f; split <;> positivity
    have hfirst : ∑ j ∈ range (J+1), f j = 0 := by
      apply sum_eq_zero
      intro j hj
      exact ite_eq_right (by have := mem_range.mp hj; omega : ¬ J < j)
    have hlast (j : ℕ) : f (J+1+j) = L*H*(1/2:ℝ)^(J+1)*(1/2:ℝ)^j := by
      unfold f
      rw [ite_eq_left (show J < J+1+j by omega), pow_add, ← mul_assoc]
    refine le_trans (show ∑ j ∈ range N, f j ≤ ∑ j ∈ range (J+1+N), f j from
      sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) (fun j _ _ => hf j)) ?_
    rw [sum_range_add, hfirst, zero_add]
    simp_rw [hlast]
    rw [← mul_sum, pow_succ]
    linarith [mul_le_mul_of_nonneg_left (sum_geometric_two_le N)
      (show 0 ≤ L*H*(1/2:ℝ)^J by positivity)]
  simp only [major, budget, sum_add_distrib]
  exact add_le_add (add_le_add h₁ h₂) h₃

def signedMass (E Z : ℕ → ℝ → ℝ) (j : ℕ) (y : ℝ) := Z j y - 2*E j y
def delta (E Z : ℕ → ℝ → ℝ) (j : ℕ) (y : ℝ) := signedMass E Z j y - signedMass E Z (j+1) y
def supDelta (E Z : ℕ → ℝ → ℝ) (H : ℝ) (j : ℕ) :=
  ⨆ y : Set.Icc (0:ℝ) H, |delta E Z j y|

/-- Uniform prefix estimates on the retained scales, elementary integer
tail beyond J, and no contribution once the upper endpoint drops below 2. -/
structure Data (E Z : ℕ → ℝ → ℝ) (J K : ℕ) (ε L H : ℝ) : Prop where
  err : 0 ≤ ε
  weight : 0 ≤ L
  length : 0 ≤ H
  split : ∀ j ≤ J, ∀ y ∈ Set.Icc (0:ℝ) H,
    |E j y - y*(1/2:ℝ)^j / 6| ≤ ε*(1/2:ℝ)^j
  cycle : ∀ j ≤ J, ∀ y ∈ Set.Icc (0:ℝ) H,
    |Z j y - y*(1/2:ℝ)^j / 3| ≤ ε*(1/2:ℝ)^j
  tail : ∀ j, J < j → j < K → ∀ y ∈ Set.Icc (0:ℝ) H,
    |signedMass E Z j y| ≤ L*(1+H*(1/2:ℝ)^j)
  stop : ∀ j, K ≤ j → ∀ y ∈ Set.Icc (0:ℝ) H, signedMass E Z j y = 0

variable {E Z : ℕ → ℝ → ℝ}

theorem width (h : Data E Z J K ε L H) (j : ℕ) (hj : j ≤ J) (y : ℝ)
    (hy : y ∈ Set.Icc (0:ℝ) H) :
    |E j y + Z j y - y*(1/2:ℝ)^j/2| ≤ 2*ε*(1/2:ℝ)^j := by
  have he := abs_le.mp (h.split j hj y hy)
  have hz := abs_le.mp (h.cycle j hj y hy)
  rw [abs_le]
  constructor <;> linarith

theorem control (h : Data E Z J K ε L H) (j : ℕ) (y : ℝ) (hy : y ∈ Set.Icc (0:ℝ) H) :
    |signedMass E Z j y| ≤ major J K ε L H j := by
  have he := h.err
  have hl := h.weight
  have hh := h.length
  unfold major
  by_cases hj : j ≤ J
  · have ha := abs_le.mp (h.split j hj y hy)
    have hb := abs_le.mp (h.cycle j hj y hy)
    unfold signedMass
    rw [abs_le, ite_eq_right (not_lt.mpr hj)]
    split <;> constructor <;> linarith
  rw [ite_eq_left (lt_of_not_ge hj)]
  by_cases hk : j < K
  · rw [ite_eq_left hk]
    linarith [h.tail j (lt_of_not_ge hj) hk y hy,
      show 0 ≤ 3*ε*(1/2:ℝ)^j by positivity]
  · rw [ite_eq_right hk,h.stop _ (le_of_not_gt hk) _ hy, abs_zero]
    positivity

/-- Infinite sum of prefix suprema and uniform control of every stopping depth. -/
theorem total (h : Data E Z J K ε L H) :
    Summable (supDelta E Z H) ∧
    ∑' j, supDelta E Z H j ≤ 2*budget J K ε L H ∧
    ∀ N : ℕ, ∀ y ∈ Set.Icc (0:ℝ) H,
      |∑ j ∈ range N, delta E Z j y| ≤ 2*budget J K ε L H := by
  let y₀ : Set.Icc (0:ℝ) H := ⟨0,le_rfl,h.length⟩
  let : Nonempty (Set.Icc (0:ℝ) H) := ⟨y₀⟩
  let B := major J K ε L H
  have hb (j) : 0 ≤ B j := (abs_nonneg _).trans (control h j 0 y₀.property)
  have hu (j) (y : Set.Icc (0:ℝ) H) : |delta E Z j y| ≤ B j + B (j+1) :=
    (abs_sub _ _).trans (add_le_add (control h _ _ y.property) (control h _ _ y.property))
  have hl (j) (y : Set.Icc (0:ℝ) H) : |delta E Z j y| ≤ supDelta E Z H j :=
    le_ciSup ⟨_, Set.forall_mem_range.mpr (hu j)⟩ y
  have hn (j) : 0 ≤ supDelta E Z H j := (abs_nonneg _).trans (hl j y₀)
  have hs (N : ℕ) : ∑ j ∈ range N, supDelta E Z H j ≤ 2*budget J K ε L H := by
    refine le_trans (sum_le_sum (fun j _ => ciSup_le (hu j))) ?_
    rw [sum_add_distrib]
    have h₁ : ∑ j ∈ range N, B j ≤ budget J K ε L H :=
      major_sum h.err h.weight h.length N
    have h₂ : ∑ j ∈ range (N+1), B j ≤ budget J K ε L H :=
      major_sum h.err h.weight h.length _
    rw [sum_range_succ'] at h₂
    linarith [hb 0]
  refine ⟨summable_of_sum_range_le hn hs, Real.tsum_le_of_sum_range_le hn hs, ?_⟩
  intro N y hy
  exact (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (fun j _ => hl j ⟨y,hy⟩)).trans (hs N))

#print axioms major_sum
#print axioms width
#print axioms control
#print axioms total
end OrbContinuous.Variation


namespace OrbContinuous.CoprimeLoss
open Finset Real

def rad (x : ℕ) := ∏ p ∈ x.primeFactors, p

/-- Uniform coprime decompositions, with no restriction between w and u. -/
def Uniform (r : ℕ) (c : ℝ) : Prop :=
  ∀ x : ℕ, 0 < x → ∃ (w : ℕ) (u : ℕ → ℕ), 0 < w ∧
    (∀ e ∈ Icc 1 r, 0 < u e) ∧
    (∀ e ∈ Icc 1 r, ∀ i ∈ Icc 1 r, e ≠ i → Nat.Coprime (u e) (u i)) ∧
    x = w * ∏ e ∈ Icc 1 r, u e ^ e ∧
    (1-c)*log x - log (rad x) ≤ ∑ e ∈ Icc 1 r, ((e:ℝ)-1)*log (u e)

def Feasible (r v : ℕ) (c : ℝ) : Prop :=
  ∃ e ∈ Icc 1 r, ∃ s : ℕ, e*s ≤ v ∧ (1-c)*(v:ℝ) ≤ 1 + ((e:ℝ)-1)*s

def Local (r : ℕ) (c : ℝ) : Prop := ∀ v : ℕ, 0 < v → Feasible r v c

variable {r : ℕ} {c : ℝ}

/-- Assemble independent local choices by assigning each prime to just one exponent. -/
theorem assemble (h : Local r c) : Uniform r c := by
  intro x hx
  let P := x.primeFactors
  let I := Icc 1 r
  let v (p : ℕ) := x.factorization p
  have hp (p : ℕ) (h : p ∈ P) : Nat.Prime p := Nat.prime_of_mem_primeFactors h
  have select (p : ℕ) (hP : p ∈ P) : ∃ e s : ℕ, e ∈ I ∧ e*s ≤ v p ∧
      (1-c)*(v p:ℝ) ≤ 1 + ((e:ℝ)-1)*s := by
    have hv : 0 < v p := by
      exact (hp p hP).factorization_pos_of_dvd hx.ne' (Nat.dvd_of_mem_primeFactors hP)
    obtain ⟨e,he,s,hs,hl⟩ := h _ hv
    exact ⟨e,s,he,hs,hl⟩
  choose! e s he hs hl using select
  let g (i p : ℕ) := if e p = i then p^(s p) else 1
  let u (i : ℕ) := ∏ p ∈ P, g i p
  let w := ∏ p ∈ P, p^(v p - e p*s p)
  have gpos (i p : ℕ) (hP : p ∈ P) : 0 < g i p := by
    unfold g
    split
    · exact pow_pos (hp p hP).pos _
    · exact one_pos
  have hcop (i : ℕ) (_ : i ∈ I) (j : ℕ) (_ : j ∈ I) (hne : i ≠ j) :
      Nat.Coprime (u i) (u j) := by
    refine Nat.coprime_prod_left_iff.mpr fun p hp' => Nat.coprime_prod_right_iff.mpr fun q hq => ?_
    unfold g
    split <;> split
    next hi hj =>
      exact Nat.coprime_pow_primes _ _ (hp _ hp') (hp _ hq)
        (by intro heq; subst q; exact hne (hi.symm.trans hj))
    all_goals simp
  refine ⟨w,u,prod_pos (fun p hP => pow_pos (hp p hP).pos _),
    fun i _ => prod_pos (gpos i), hcop, ?_, ?_⟩
  · change x = w * ∏ i ∈ I, u i ^ i
    unfold u w
    simp_rw [← Finset.prod_pow]
    rw [prod_comm, ← prod_mul_distrib]
    refine (Nat.prod_primeFactors_pow_factorization hx.ne').trans (prod_congr rfl ?_)
    intro p hP
    change p ^ v p = p^(v p - e p*s p) * ∏ i ∈ I, g i p ^ i
    rw [prod_eq_single_of_mem (e p) (he p hP)]
    · simp only [g, ↓reduceIte, ← pow_mul, ← pow_add]
      rw [Nat.mul_comm (s p), Nat.sub_add_cancel (hs p hP)]
    · intro i _ hi
      simp [g, Ne.symm hi]
  · have hlog : log x = ∑ p ∈ P, (v p:ℝ)*log p := by
      conv => lhs; rw [Nat.prod_primeFactors_pow_factorization hx.ne']
      push_cast
      rw [Real.log_prod (fun p hP => pow_ne_zero _ (by exact_mod_cast (hp p hP).ne_zero))]
      simp only [Real.log_pow, v, P]
    have hrad : log (rad x) = ∑ p ∈ P, log p := by
      unfold rad
      rw [Nat.cast_prod, Real.log_prod (fun p hP => by exact_mod_cast (hp p hP).ne_zero)]
    have hug (i : ℕ) : log (u i) = ∑ p ∈ P, log (g i p) := by
      unfold u
      rw [Nat.cast_prod, Real.log_prod (fun p hP => by exact_mod_cast (gpos i p hP).ne')]
    rw [hlog, hrad, mul_sum, ← sum_sub_distrib]
    change _ ≤ ∑ i ∈ I, ((i:ℝ)-1)*log (u i)
    simp_rw [hug, mul_sum]
    rw [sum_comm]
    apply sum_le_sum
    intro p hP
    rw [sum_eq_single_of_mem (e p) (he p hP)]
    · simp only [g, ↓reduceIte, Nat.cast_pow, log_pow]
      have hlogp := Real.log_nonneg (show 1 ≤ (p:ℝ) by exact_mod_cast (hp p hP).one_le)
      linarith [mul_le_mul_of_nonneg_right (hl p hP) hlogp]
    · intro i _ hi
      simp [g, Ne.symm hi]

/-- A single prime power detects the necessary loss, by pairwise coprimality. -/
theorem necessary (hr : 1 ≤ r) (h : Uniform r c) : Local r c := by
  intro v hv
  let I := Icc 1 r
  obtain ⟨w,u,hw,hu,hc,hx,hlog⟩ := h (2^v) (by positivity)
  have hpow (i : ℕ) (hi : i ∈ I) : u i ^ i ∣ 2^v := by
    rw [hx]
    exact dvd_mul_of_dvd_right (dvd_prod_of_mem _ hi) _
  have repr (i : ℕ) (hi : i ∈ I) : ∃ s : ℕ, u i = 2^s ∧ i*s ≤ v := by
    have hd := (dvd_pow_self (u i) (show i ≠ 0 from (show 0 < i from (mem_Icc.mp hi).1).ne')).trans (hpow i hi)
    obtain ⟨s,_,he⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hd
    refine ⟨s,he,?_⟩
    have hp := Nat.le_of_dvd (by positivity : 0 < 2^v) (hpow i hi)
    rw [he, ← pow_mul, Nat.mul_comm s] at hp
    exact (pow_le_pow_iff_right₀ (by decide : 1 < (2:ℕ))).mp hp
  have hsingle : ∃ i ∈ I, ∀ j ∈ I, j ≠ i → u j = 1 := by
    by_cases h' : ∃ i ∈ I, u i ≠ 1
    · obtain ⟨i,hi,hn⟩ := h'
      refine ⟨i,hi,?_⟩
      intro j hj hji
      obtain ⟨a,ha,_⟩ := repr i hi
      obtain ⟨b,hb,_⟩ := repr j hj
      by_contra hn'
      have h₂ : 2 ∣ u i := ha.symm ▸ dvd_pow_self 2 (show a ≠ 0 by intro ha'; simp [ha,ha'] at hn)
      have h₃ : 2 ∣ u j := hb.symm ▸ dvd_pow_self 2 (show b ≠ 0 by intro hb'; simp [hb,hb'] at hn')
      have ho := Nat.dvd_gcd h₂ h₃
      rw [(hc i hi j hj (Ne.symm hji)).gcd_eq_one] at ho
      exact absurd ho (by decide)
    · push Not at h'
      exact ⟨1,mem_Icc.mpr ⟨le_rfl,hr⟩,fun j hj _ => h' j hj⟩
  obtain ⟨i,hi,hrest⟩ := hsingle
  obtain ⟨s,he,hs⟩ := repr i hi
  refine ⟨i,hi,s,hs,?_⟩
  have hr' : rad (2^v) = 2 := by simp [rad,Nat.primeFactors_prime_pow hv.ne' Nat.prime_two]
  rw [hr', sum_eq_single_of_mem i hi] at hlog
  · rw [he] at hlog
    push_cast at hlog
    rw [log_pow,log_pow] at hlog
    apply le_of_mul_le_mul_right _ (Real.log_pos (by norm_num : (1:ℝ) < 2))
    linarith
  · intro j hj hji
    simp [hrest j hj hji]

#print axioms assemble
#print axioms necessary

/-- The integer e maximizing the local saving. -/
def point (r : ℕ) (hr : 1 ≤ r) (v : ℕ) : ℝ :=
  1 - (1 + (Icc 1 r).sup' ⟨1,mem_Icc.mpr ⟨le_rfl,hr⟩⟩
    (fun e => ((e:ℝ)-1)*(v/e : ℕ)))/v

theorem point_iff (hr : 1 ≤ r) {v : ℕ} (hv : 0 < v) :
    point r hr v ≤ c ↔ Feasible r v c := by
  have hpos : 0 < (v:ℝ) := by positivity
  unfold point
  rw [sub_le_comm, le_div_iff₀ hpos, ← sub_le_iff_le_add']
  erw [le_sup'_iff]
  constructor
  · rintro ⟨e,he,h⟩
    exact ⟨e,he,v/e,Nat.mul_div_le v e,by linarith⟩
  · rintro ⟨e,he,s,hs,h⟩
    have he' := (mem_Icc.mp he).1
    have h₁ : s ≤ v/e := (Nat.le_div_iff_mul_le (show 0 < e from he')).mpr (by rw [Nat.mul_comm]; exact hs)
    have h₂ : (s:ℝ) ≤ (v/e : ℕ) := by exact_mod_cast h₁
    have h₃ : (1:ℝ) ≤ e := by exact_mod_cast he'
    exact ⟨e,he,by linarith [mul_le_mul_of_nonneg_left h₂ (sub_nonneg.mpr h₃)]⟩

def upper (r : ℕ) := 2*((r:ℝ)-2)/((r:ℝ)^2-r-1)

theorem adjacent (hr : 3 ≤ r) : Local r (upper r) := by
  intro v hv
  let m := v/r
  let t := v%r
  have hr' : (3:ℝ) ≤ r := by exact_mod_cast hr
  have ht : t < r := Nat.mod_lt _ (by omega)
  have heq : v = r*m + t := (Nat.div_add_mod v r).symm
  have he : (v:ℝ) = r*(m:ℝ) + t := by exact_mod_cast heq
  have hd : 0 < (r:ℝ)^2-r-1 := by nlinarith
  have ht' : (t:ℝ)+1 ≤ r := by exact_mod_cast ht
  have hb : (0:ℝ) ≤ (r:ℝ)^2-3*r+1 := by nlinarith
  by_cases h : t ≤ m
  · refine ⟨r,mem_Icc.mpr ⟨by omega,le_rfl⟩,m,by omega,?_⟩
    have hm : (t:ℝ) ≤ m := by exact_mod_cast h
    unfold upper
    rw [he, sub_mul, one_mul, div_mul_eq_mul_div, sub_le_comm, le_div_iff₀ hd]
    linarith [mul_nonneg hb (sub_nonneg.mpr hm)]
  · let s := m+1
    let e := v/s
    have hs : 0 < s := Nat.succ_pos _
    have he₁ : 1 ≤ e := (Nat.le_div_iff_mul_le hs).mpr (by rw [one_mul]; omega)
    have he₂ : e ≤ r := by
      apply Nat.le_of_lt_succ
      rw [show e = v/s from rfl, Nat.div_lt_iff_lt_mul hs]
      change v < (r+1)*(m+1)
      nlinarith
    have hm : (m:ℝ)+1 ≤ t := by exact_mod_cast (show m < t by omega)
    have hm' : (m:ℝ)+2 ≤ r := by linarith
    have hg : v < (e+1)*s := (Nat.div_lt_iff_lt_mul hs).mp (show v/s < e + 1 from Nat.lt_succ_self _)
    have hg' : (v:ℝ)+1 ≤ (e+1:ℝ)*s := by exact_mod_cast hg
    have hs' : (s:ℝ) = m+1 := by simp [s]
    refine ⟨e,mem_Icc.mpr ⟨he₁,he₂⟩,s,Nat.div_mul_le_self v s,?_⟩
    have hsav : (v:ℝ) - 2*m ≤ 1 + ((e:ℝ)-1)*s := by linarith
    refine le_trans ?_ hsav
    unfold upper
    rw [he, sub_mul, one_mul, div_mul_eq_mul_div, sub_le_comm, le_div_iff₀ hd]
    linarith [mul_nonneg (by linarith : 0 ≤ (r:ℝ)-2) (sub_nonneg.mpr hm)]

private theorem odd_lower {v : ℕ} (hr : 3 ≤ r) (hv : r+2 ≤ v)
    (ho : v%2 = 1) (h : Feasible r v c) : 2/(v:ℝ) ≤ c := by
  obtain ⟨e,he,s,hs,hc⟩ := h
  obtain ⟨h₁,h₂⟩ := mem_Icc.mp he
  have ht : (e-1)*s+3 ≤ v := by
    by_cases h : 3 ≤ s
    · rw [Nat.sub_mul, one_mul]
      have hh : s ≤ e*s := by nlinarith
      omega
    have h₂' : s ≤ 2 := by omega
    interval_cases s <;> norm_num at * <;> omega
  have ht' : (((e-1:ℕ):ℝ))*s+3 ≤ v := by exact_mod_cast ht
  rw [Nat.cast_sub h₁, Nat.cast_one] at ht'
  rw [div_le_iff₀ (by exact_mod_cast (show 0 < v by omega) : (0:ℝ)<v)]
  linarith

def cut (r : ℕ) := ⌈(r:ℝ)*(r+3)*(r-2)/(r-3)⌉₊

theorem cut_large (hr : 4 ≤ r) : r+3 ≤ cut r := by
  have h : (4:ℝ) ≤ r := by exact_mod_cast hr
  have hl : (r:ℝ)+3 ≤ (cut r:ℝ) := by
    refine le_trans ?_ (Nat.le_ceil _)
    rw [le_div_iff₀ (by linarith : (0:ℝ) < r-3)]
    nlinarith [mul_nonneg (show 0 ≤ (r:ℝ)+3 by positivity)
      (show 0 ≤ (r:ℝ)*(r-2)-(r-3) by nlinarith)]
  exact_mod_cast hl

theorem beyond (hr : 4 ≤ r) {v : ℕ} (hv : cut r < v) (hc : 2/((r:ℝ)+3) ≤ c) :
    Feasible r v c := by
  have hr' : (4:ℝ) ≤ r := by exact_mod_cast hr
  have hv' : (cut r : ℝ) < v := by exact_mod_cast hv
  have hcut : (r:ℝ)*(r+3)*(r-2)/(r-3) < v := lt_of_le_of_lt (Nat.le_ceil _) hv'
  rw [div_lt_iff₀ (by linarith : (0:ℝ)<r-3)] at hcut
  have hd : v+1 ≤ r*(v/r+1) := by
    have hh := (Nat.div_lt_iff_lt_mul (by omega : 0 < r)).mp (show v/r < v/r + 1 from Nat.lt_succ_self _)
    rw [Nat.mul_comm (v/r+1)] at hh
    exact hh
  have hd' : (v:ℝ)+1 ≤ (r:ℝ)*((v/r:ℕ)+1:ℝ) := by exact_mod_cast hd
  refine ⟨r,mem_Icc.mpr ⟨by omega,le_rfl⟩,v/r,Nat.mul_div_le v r,?_⟩
  refine le_trans (mul_le_mul_of_nonneg_right (sub_le_sub_left hc 1) (by positivity : 0 ≤ (v:ℝ))) ?_
  field_simp
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (r:ℝ))
  linarith [mul_nonneg (show 0 ≤ (r:ℝ)-1 by linarith) (show 0 ≤ (r:ℝ)+3 by positivity),
    mul_le_mul_of_nonneg_left hd' (show 0 ≤ ((r:ℝ)-1)*(r+3) by
    exact mul_nonneg (by linarith) (by positivity))]

def optimum (r : ℕ) (hr : 4 ≤ r) : ℝ :=
  (Icc 1 (cut r)).sup' ⟨1,mem_Icc.mpr ⟨le_rfl,by have := cut_large hr; omega⟩⟩
    (point r (by omega))

theorem lower (hr : 4 ≤ r) : 2/((r:ℝ)+3) ≤ optimum r hr := by
  let v := 2*(r/2)+3
  have h1 : r+2 ≤ v := by unfold v; omega
  have h2 : v ≤ r+3 := by unfold v; omega
  have hp : 0 < v := by omega
  have hv : v ∈ Icc 1 (cut r) := mem_Icc.mpr ⟨hp,h2.trans (cut_large hr)⟩
  have hpoint : point r (by omega) v ≤ optimum r hr := Finset.le_sup' _ hv
  have hl := odd_lower (show 3 ≤ r by omega) h1 (by unfold v; omega)
    ((point_iff (by omega) hp).mp hpoint)
  exact (div_le_div_of_nonneg_left (by norm_num) (by positivity)
    (show (v:ℝ) ≤ r+3 by exact_mod_cast h2)).trans hl

theorem sharp (hr : 4 ≤ r) : Uniform r c ↔ optimum r hr ≤ c := by
  constructor
  · intro h
    unfold optimum
    erw [sup'_le_iff]
    exact fun v hv => (point_iff _ (mem_Icc.mp hv).1).mpr (necessary (by omega) h v (mem_Icc.mp hv).1)
  · intro h
    apply assemble
    intro v hv
    by_cases hs : v ≤ cut r
    · exact (point_iff (by omega) hv).mp (le_trans
        (Finset.le_sup' _ (mem_Icc.mpr ⟨hv,hs⟩)) h)
    · exact beyond hr (by omega) ((lower hr).trans h)

theorem both_bounds (hr : 4 ≤ r) : 2/((r:ℝ)+3) ≤ optimum r hr ∧
    optimum r hr ≤ upper r ∧ upper r < 2/((r:ℝ)+1) := by
  refine ⟨lower hr, (sharp hr).mp (assemble (adjacent (by omega))), ?_⟩
  have hr' : (4:ℝ) ≤ r := by exact_mod_cast hr
  unfold upper
  rw [div_lt_div_iff₀ (by nlinarith) (by positivity)]
  linarith

#print axioms adjacent
#print axioms sharp
#print axioms both_bounds

theorem reciprocal_lower (hr : 1 ≤ r) (h : Local r c) : 1/(r:ℝ) ≤ c := by
  have hr' : 0 < (r:ℝ) := by exact_mod_cast hr
  rw [div_le_iff₀ hr']
  by_contra! hl
  have hh : 0 < 1-c*r := by linarith
  obtain ⟨v,hv⟩ := exists_nat_gt ((r:ℝ)/(1-c*r))
  have hv' : 0 < v := by
    have : 0 < (v:ℝ) := lt_trans (by positivity) hv
    exact_mod_cast this
  obtain ⟨e,he,s,hs,h₀⟩ := h v hv'
  have he' : (e:ℝ) ≤ r := by exact_mod_cast (mem_Icc.mp he).2
  have hs' : (e:ℝ)*s ≤ v := by exact_mod_cast hs
  have h₁ := mul_le_mul_of_nonneg_right he' (Nat.cast_nonneg (α:=ℝ) s)
  have h₂ := mul_le_mul_of_nonneg_left hs' (show (0:ℝ) ≤ r-1 by
    have : (1:ℝ) ≤ r := by exact_mod_cast hr
    linarith)
  linarith [(div_lt_iff₀ hh).mp hv, mul_le_mul_of_nonneg_left h₀ hr'.le]

theorem small_values :
    IsLeast {t : ℝ | Uniform 1 t} 1 ∧ IsLeast {t : ℝ | Uniform 2 t} (1/2) ∧
      IsLeast {t : ℝ | Uniform 3 t} (2/5) := by
  constructor
  · constructor
    · apply assemble
      intro v _
      exact ⟨1,by simp,0,by simp,by norm_num⟩
    · intro t ht
      simpa using reciprocal_lower (r:=1) (by decide) (necessary (by decide) ht)
  constructor
  · constructor
    · apply assemble
      intro v _
      refine ⟨2,by simp,v/2,Nat.mul_div_le v 2,?_⟩
      have h : (v:ℝ) ≤ 2*((v/2:ℕ):ℝ)+1 := by
        exact_mod_cast (show v ≤ 2*(v/2)+1 by omega)
      norm_num only [Nat.cast_ofNat]
      linarith
    · intro t ht
      simpa using reciprocal_lower (r:=2) (by decide) (necessary (by decide) ht)
  · constructor
    · have h := assemble (adjacent (r:=3) (by decide))
      norm_num [upper] at h
      exact h
    · intro t ht
      simpa using odd_lower (r:=3) (v:=5) (by decide) (by decide) (by decide)
        (necessary (r:=3) (by decide) ht 5 (by decide))

theorem optimum_isLeast (hr : 4 ≤ r) :
    IsLeast {t : ℝ | Uniform r t} (optimum r hr) :=
  ⟨(sharp hr).mpr le_rfl, fun _ h => (sharp hr).mp h⟩

#print axioms small_values
#print axioms optimum_isLeast
end OrbContinuous.CoprimeLoss


namespace OrbContinuous.Products
open Finset

variable {α : Type*} [Fintype α] (n : α → ℕ) (k : ℕ)
def value (p : Fin k → α) := ∏ j, n (p j)
def products := univ.image (value n k)
def coeff (m : ℕ) := (univ.filter (fun p => value n k p = m)).card

theorem grouped {R : Type*} [CommSemiring R] (f : ℕ → R) :
    ∑ p, f (value n k p) = ∑ m ∈ products n k, (coeff n k m:R)*f m := by
  have h : ∀ p ∈ (univ : Finset (Fin k → α)), value n k p ∈ products n k :=
    fun p hp => mem_image_of_mem _ hp
  rw [← sum_fiberwise_of_maps_to h]
  refine sum_congr rfl ?_
  intro m _
  unfold coeff
  rw [← nsmul_eq_mul, ← sum_const]
  apply sum_congr rfl
  intro p hp
  rw [(mem_filter.mp hp).2]

/-- The exact coefficient polynomial of the kth power on one block. -/
theorem expansion (z : ℂ) :
    (∑ a, (n a : ℂ)^z)^k = ∑ m ∈ products n k, (coeff n k m:ℂ)*(m:ℂ)^z := by
  let phi : ℕ →* ℂ :=
    { toFun := fun m => (m:ℂ)^z
      map_one' := by simp
      map_mul' := by intro a b; rw [Nat.cast_mul, Complex.natCast_mul_cpow] }
  rw [Fintype.sum_pow, ← grouped n k (fun m => (m:ℂ)^z)]
  apply sum_congr rfl
  intro p _
  exact (map_prod phi (fun j => n (p j)) univ).symm

theorem mass :
    ∑ m ∈ products n k, coeff n k m = (Fintype.card α)^k := by
  classical
  simpa [Fintype.card_fun] using (grouped n k (fun _ => (1:ℕ))).symm

theorem square_mass (B : ℝ) (h : ∀ m ∈ products n k, (coeff n k m:ℝ) ≤ B) :
    ∑ m ∈ products n k, (coeff n k m:ℝ)^2 ≤ B * (Fintype.card α:ℝ)^k := by
  have he := congrArg (fun m : ℕ => (m:ℝ)) (mass n k)
  push_cast at he
  rw [← he, mul_sum]
  apply sum_le_sum
  intro m hm
  rw [sq]
  exact mul_le_mul_of_nonneg_right (h m hm) (by positivity)

/-- Exact two-point denominator bound, off the diagonal when used in the mean. -/
theorem log_gap {a b N : ℝ} (ha : 0 < a) (hb : 0 < b) (ha' : a ≤ N) (hb' : b ≤ N) :
    |a-b| ≤ N * |Real.log (a/b)| := by
  have one (x y : ℝ) (hx : 0 < x) (hy : 0 < y) (hy' : y ≤ N) :
      y-x ≤ N*|Real.log (x/y)| := by
    have ht := Real.log_le_sub_one_of_pos (div_pos hx hy)
    have hm := mul_le_mul_of_nonneg_right ht hy.le
    rw [sub_mul, div_mul_cancel₀ _ hy.ne', one_mul] at hm
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hy' (abs_nonneg _))
    linarith [mul_le_mul_of_nonneg_left (neg_le_abs (Real.log (x/y))) hy.le]
  rw [abs_le]
  have h₁ := one a b ha hb hb'
  have h₂ := one b a hb ha ha'
  rw [← inv_div a b, Real.log_inv, abs_neg] at h₂
  constructor <;> linarith

#print axioms expansion
#print axioms mass
#print axioms square_mass
#print axioms log_gap
end OrbContinuous.Products
