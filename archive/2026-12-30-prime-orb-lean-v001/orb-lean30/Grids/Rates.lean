import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.SpecialFunctions.Pow.Real

noncomputable section
-- Self-contained copy of the summable majorant in Moments, lines 310–433.
namespace OrbContinuous.QuantitativeVariation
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
end OrbContinuous.QuantitativeVariation

namespace OrbContinuous.QuantitativeVariation
open Filter Real Finset

def scale (X : ℝ) := (log X / log (log X))^(1/3:ℝ)

/-- All polynomially long intervals absorb the terminal integer count
and geometric tail, with one choice of reduced exponential rate. -/
theorem absorption {α c : ℝ} (hα : 0 < α) (hc : 0 < c) (A : ℝ) :
    ∃ d : ℝ, 0 < d ∧ d ≤ c ∧ ∀ᶠ X : ℝ in atTop,
      0 ≤ scale X ∧ A*log X ≤ exp (d*scale X) ∧
      exp (3*d*scale X) ≤ X^α ∧ (1/2:ℝ)^⌊scale X⌋₊ ≤ exp (-(2*d)*scale X) := by
  have hl : 0 < log 2 := log_pos (by norm_num)
  let d := min (min c 1) (min (α/3) (log 2/4))
  have hd : 0 < d := by unfold d; positivity
  have hd1 : d ≤ 1 := by unfold d; exact (min_le_left _ _).trans (min_le_right _ _)
  have hd2 : d ≤ α/3 := by unfold d; exact (min_le_right _ _).trans (min_le_left _ _)
  have hd3 : d ≤ log 2/4 := by unfold d; exact (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨d,hd,by unfold d; exact (min_le_left _ _).trans (min_le_left _ _),?_⟩
  have ht : Tendsto (fun X : ℝ => log (log X)) atTop atTop := tendsto_log_atTop.comp tendsto_log_atTop
  filter_upwards [eventually_gt_atTop (1:ℝ), ht.eventually (eventually_ge_atTop 1),
    tendsto_log_atTop.eventually (eventually_ge_atTop A),
    ht.eventually ((tendsto_exp_div_pow_atTop 4).eventually (eventually_ge_atTop (8/d^3)))]
    with X hX hz ha he
  let z := log (log X)
  have hx : 0 < log X := log_pos hX
  have hz' : 1 ≤ z := hz
  have hz0 : 0 < z := by linarith
  have hT : 0 < scale X := Real.rpow_pos_of_pos (div_pos hx hz0) _
  have cube : scale X ^ 3 = log X / z := by
    unfold scale
    rw [← Real.rpow_mul_natCast (div_pos hx hz0).le]
    norm_num [z]
  change 8/d^3 ≤ exp z / z^4 at he
  rw [div_le_div_iff₀ (by positivity) (by positivity),
    show exp z = log X from exp_log hx] at he
  have hzT : 2*z ≤ d*scale X := by
    apply le_of_not_gt
    intro h
    have h' := pow_lt_pow_left₀ h (by positivity) (by decide : 3 ≠ 0)
    rw [mul_pow,cube,← mul_div_assoc,div_lt_iff₀ hz0] at h'
    linarith
  have hT2 : 2 ≤ scale X := by linarith [mul_le_mul_of_nonneg_right hd1 hT.le]
  have hxT : scale X ≤ log X := by
    calc
      _ ≤ scale X ^ 3 := by
        simpa using pow_le_pow_right₀ (show 1 ≤ scale X by linarith) (by decide : 1 ≤ 3)
      _ ≤ log X := by rw [cube]; exact div_le_self hx.le hz'
  refine ⟨hT.le,?_,?_,?_⟩
  · calc
      _ ≤ log X * log X := mul_le_mul_of_nonneg_right ha hx.le
      _ = exp (2*z) := by rw [two_mul,exp_add,show exp z = log X from exp_log hx]
      _ ≤ _ := exp_le_exp.mpr hzT
  · rw [Real.rpow_def_of_pos (by linarith : 0 < X), exp_le_exp]
    linarith [mul_le_mul_of_nonneg_right hd2 hT.le, mul_le_mul_of_nonneg_left hxT hα.le]
  · have hfloor : scale X < ⌊scale X⌋₊ + 1 := Nat.lt_floor_add_one _
    rw [← Real.log_le_log_iff (by positivity) (by positivity), log_pow, log_exp,
      one_div,log_inv]
    linarith [mul_le_mul_of_nonneg_right hd3 hT.le,
      mul_le_mul_of_nonneg_right (show scale X / 2 ≤ (⌊scale X⌋₊:ℝ) by linarith) hl.le]

/-- (291) with explicit constants. The prefix hypotheses are the two
even-class estimates at all retained depths. K and L may depend on X. -/
theorem exponential {α c : ℝ} (hα : 0 < α) (hc : 0 < c) (A B : ℝ) (hb : 0 ≤ B) :
    ∃ d : ℝ, 0 < d ∧ ∀ᶠ X : ℝ in atTop, ∀ H : ℝ, X^α ≤ H → ∀ K : ℕ, K ≤ A*log X →
      ∀ L : ℝ, L ≤ A*log X → ∀ E Z : ℕ → ℝ → ℝ,
      Data E Z ⌊scale X⌋₊ K (B * H * exp (-c*scale X)) L H →
      2*budget ⌊scale X⌋₊ K (B * H * exp (-c*scale X)) L H ≤ (12*B+4)*H*exp (-d*scale X) := by
  obtain ⟨d,hd,hdc,ht⟩ := absorption hα hc A
  refine ⟨d,hd,?_⟩
  filter_upwards [ht] with X hx
  obtain ⟨hp,hA,hlog,hgeom⟩ := hx
  intro H hH K hK L hL E Z h
  have hl := h.weight
  have hh := h.length
  have h₁ : B * H * exp (-c*scale X) ≤ B * H * exp (-d*scale X) := by
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (neg_le_neg hdc) hp)) (by positivity)
  have h₂ : K * L ≤ H * exp (-d*scale X) := by
    calc
      _ ≤ exp (d*scale X) * exp (d*scale X) :=
        mul_le_mul (hK.trans hA) (hL.trans hA) hl (by positivity)
      _ = exp (3*d*scale X) * exp (-d*scale X) := by rw [← exp_add,← exp_add]; congr 1; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (hlog.trans hH) (by positivity)
  have h₃ : L * H * (1/2:ℝ)^⌊scale X⌋₊ ≤ H * exp (-d*scale X) := by
    refine (mul_le_mul (mul_le_mul_of_nonneg_right (hL.trans hA) hh) hgeom
      (by positivity) (by positivity)).trans ?_
    rw [mul_comm (exp _) H, mul_assoc, ← exp_add]
    exact le_of_eq (by congr 2; ring)
  unfold budget
  linarith

#print axioms absorption
#print axioms exponential
/-- A direct tail bound for prime or prime-power marks indexed by
integers, with the lower endpoint excluded and the upper endpoint included. -/
theorem integer_bound {x y H L : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hy' : y ≤ H)
    (hl : 0 ≤ L) (j : ℕ) (a : ℕ → ℝ)
    (ha : ∀ n ∈ Ioc ⌊x/2^j⌋₊ ⌊(x+y)/2^j⌋₊, |a n| ≤ L) :
    |∑ n ∈ Ioc ⌊x/2^j⌋₊ ⌊(x+y)/2^j⌋₊, a n| ≤ L*(1+H*(1/2:ℝ)^j) := by
  have hm : x/2^j ≤ (x+y)/2^j := div_le_div_of_nonneg_right (by linarith) (by positivity)
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum ha).trans ?_)
  rw [sum_const, nsmul_eq_mul, Nat.card_Ioc, Nat.cast_sub (Nat.floor_mono hm), mul_comm _ L]
  apply mul_le_mul_of_nonneg_left _ hl
  have hl₁ := Nat.lt_floor_add_one (x/2^j)
  have hu₁ := Nat.floor_le (show 0 ≤ (x+y)/2^j by positivity)
  rw [div_pow, one_pow, ← mul_div_assoc, mul_one]
  rw [add_div] at hu₁ ⊢
  linarith [div_le_div_of_nonneg_right hy' (by positivity : (0:ℝ) ≤ 2^j)]

theorem integer_stop {x y : ℝ} (j : ℕ) (ha : (x+y)/2^j < 2) (a : ℕ → ℝ)
    (h : ∀ n < 2, a n = 0) :
    ∑ n ∈ Ioc ⌊x/2^j⌋₊ ⌊(x+y)/2^j⌋₊, a n = 0 := by
  apply sum_eq_zero
  intro n hn
  apply h
  exact lt_of_le_of_lt (mem_Ioc.mp hn).2
    ((Nat.floor_lt' (by norm_num : (2:ℕ) ≠ 0)).mpr (by simpa using ha))

#print axioms integer_bound
#print axioms integer_stop
/-- The conditional analytic conclusion of Theorem 64.2. Only the
two retained class estimates, the prefix representation, a polynomial support
window and individual logarithmic weights are used. K is chosen in the proof. -/
theorem of_prefixes {α c A B : ℝ} (hα : 0 < α) (hc : 0 < c) (ha : 0 < A) (hb : 0 ≤ B) :
    ∃ d : ℝ, 0 < d ∧ ∀ᶠ X : ℝ in atTop, ∀ x H : ℝ, 0 ≤ x → X^α ≤ H → x+H ≤ X^A →
      ∀ a : ℕ → ℝ, (∀ n < 2, a n = 0) → (∀ n : ℕ, (n:ℝ) ≤ x+H → |a n| ≤ A*log X) →
      ∀ E Z : ℕ → ℝ → ℝ,
      (∀ j : ℕ, ∀ y ∈ Set.Icc (0:ℝ) H,
        signedMass E Z j y = ∑ n ∈ Ioc ⌊x/2^j⌋₊ ⌊(x+y)/2^j⌋₊, a n) →
      (∀ j ≤ ⌊scale X⌋₊, ∀ y ∈ Set.Icc (0:ℝ) H,
        |E j y - y*(1/2:ℝ)^j / 6| ≤ B*H*exp (-c*scale X)*(1/2:ℝ)^j) →
      (∀ j ≤ ⌊scale X⌋₊, ∀ y ∈ Set.Icc (0:ℝ) H,
        |Z j y - y*(1/2:ℝ)^j / 3| ≤ B*H*exp (-c*scale X)*(1/2:ℝ)^j) →
      Summable (supDelta E Z H) ∧
      (∑' j, supDelta E Z H j) ≤ (12*B+4)*H*exp (-d*scale X) ∧
      (∀ N : ℕ, ∀ y ∈ Set.Icc (0:ℝ) H,
        |∑ j ∈ range N, delta E Z j y| ≤ (12*B+4)*H*exp (-d*scale X)) ∧
      (∀ j ≤ ⌊scale X⌋₊, ∀ y ∈ Set.Icc (0:ℝ) H,
        |E j y + Z j y - y*(1/2:ℝ)^j/2| ≤ 2*(B*H*exp (-c*scale X))*(1/2:ℝ)^j) := by
  have h₂ : 0 < log 2 := log_pos (by norm_num)
  let C := (A/log 2+1)+A
  obtain ⟨d,hd,ht⟩ := exponential hα hc C B hb
  refine ⟨d,hd,?_⟩
  filter_upwards [ht, tendsto_log_atTop.eventually (eventually_ge_atTop 1),
    eventually_gt_atTop (1:ℝ)] with X hX hlog hx
  intro x H hx0 hH high a hzero hmark E Z hsum he hz
  have hx' : 0 < X := by linarith
  have hh : 0 ≤ H := (Real.rpow_nonneg hx'.le α).trans hH
  have hp : 0 < log X := log_pos hx
  let K := ⌈A*log X / log 2⌉₊
  have hK : (K:ℝ) ≤ C*log X := by
    have hu := Nat.ceil_lt_add_one (show 0 ≤ A*log X/log 2 by positivity)
    change (K:ℝ) < A*log X/log 2 + 1 at hu
    unfold C
    rw [show A*log X/log 2 = (A/log 2)*log X by ring] at hu
    linarith [mul_nonneg ha.le hp.le]
  have hL : A*log X ≤ C*log X :=
    mul_le_mul_of_nonneg_right (by unfold C; linarith [show 0 ≤ A/log 2 by positivity]) hp.le
  suffices h : Data E Z ⌊scale X⌋₊ K (B * H * exp (-c*scale X)) (A*log X) H by
    have hu := hX H hH K hK (A*log X) hL E Z h
    obtain ⟨hs,hv,hdp⟩ := total h
    exact ⟨hs,hv.trans hu,fun n y hy => (hdp n y hy).trans hu,width h⟩
  refine ⟨by positivity,by positivity,hh,he,hz,?_,?_⟩
  · intro j _ _ y hy
    rw [hsum j y hy]
    apply integer_bound hx0 hy.1 hy.2 (by positivity)
    intro n hn
    have hp' := Nat.floor_le (show 0 ≤ (x+y)/2^j from div_nonneg (add_nonneg hx0 hy.1) (by positivity))
    have hn' : (n:ℝ) ≤ (⌊(x+y)/2^j⌋₊:ℝ) := by exact_mod_cast (mem_Ioc.mp hn).2
    exact hmark n (hn'.trans (hp'.trans ((div_le_self (add_nonneg hx0 hy.1)
      (one_le_pow₀ (by norm_num))).trans (add_le_add le_rfl hy.2))))
  · intro j hj y hy
    rw [hsum j y hy]
    have hb' : X^A ≤ (2:ℝ)^j := by
      rw [Real.rpow_def_of_pos hx', ← Real.log_le_log_iff (by positivity) (by positivity),
        log_exp,log_pow]
      have hc' : A*log X/log 2 ≤ (j:ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast hj)
      linarith [(div_le_iff₀ h₂).mp hc']
    refine integer_stop j ?_ a hzero
    rw [div_lt_iff₀ (by positivity)]
    linarith [hy.2,show 0 < (2:ℝ)^j by positivity]

#print axioms of_prefixes
end OrbContinuous.QuantitativeVariation

