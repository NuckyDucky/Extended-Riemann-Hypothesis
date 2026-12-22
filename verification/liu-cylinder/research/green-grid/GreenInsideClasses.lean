import GreenInsideMean

/-! Resolving each inside-out value by the two contributing trace classes.
The common reference is a parameter, never inferred from a contrast. -/
noncomputable section
namespace GreenInsideClasses
open Finset PrimeHorn PrimeHorn.AllRanks FieldTarget GreenWaveCell GreenRankCarry
open GreenPreviousSigns GreenInsideOut GreenInsideMean
open GreenPrimeTest (exposure response)
open GreenSquareSampling (stride positive)
open GreenPrimeGram GreenTraffic DyadicPrimeWindow
open SuperZetaResearch.LiuComparison

variable (P : PlaceChoices)

def share (d u : ℝ) (k : ℕ) := -d * pooled P d u k
def weight (d u v : ℝ) (p : ℕ) := exposure u v (share P d u) p

theorem nonneg {d : ℝ} (hd : d = 1 ∨ d = -1) (u : ℝ) (k : ℕ) :
    0 ≤ share P d u k := by
  rw [share,pooled,avg,← mul_div_assoc,mul_sum]
  refine div_nonneg (sum_nonneg fun q _ => ?_) (Nat.cast_nonneg _)
  unfold test label
  rcases hd with rfl | rfl <;> split <;> norm_num

theorem cover (u : ℝ) (k : ℕ) : share P 1 u k + share P (-1) u k = 1 := by
  unfold share pooled avg
  rw [← mul_div_assoc,← mul_div_assoc,← add_div,mul_sum,mul_sum,← sum_add_distrib]
  have hq : ∀ q ∈ moduli u,
      -(1:ℝ) * test 1 (memory P q) k + -(-1:ℝ) * test (-1) (memory P q) k = 1 := by
    intro q _
    unfold test
    ring
  rw [sum_congr rfl hq,sum_const,count,nsmul_eq_mul,mul_one,
    div_self (Nat.cast_pos.mpr (positive u)).ne']

theorem weight_nonneg {d : ℝ} (hd : d = 1 ∨ d = -1) (u v : ℝ) (p : ℕ) :
    0 ≤ weight P d u v p := by
  unfold weight exposure
  apply sum_nonneg
  intro k _
  split
  · exact mul_nonneg (h_nonneg _ _ _) (nonneg P hd _ _)
  · exact le_rfl

theorem split_weight (u v : ℝ) (p : ℕ) :
    weight P 1 u v p + weight P (-1) u v p = exposure u v (fun _ => 1) p := by
  unfold weight exposure
  rw [← sum_add_distrib]
  refine sum_congr rfl fun k _ => ?_
  by_cases hp : p ∈ cellIndices k
  · simp only [hp,ite_true,← mul_add,cover]
  · simp [hp]

/-- Identity mass per group element. The factor two in the green coefficient is removed. -/
def I (d u v : ℝ) := (∑ p ∈ indices (s u v), green P p * weight P d u v p) / 2
/-- Turn mass divided equally between the two cycles. -/
def C (d u v : ℝ) := (∑ p ∈ indices (s u v), turn P p * weight P d u v p) / 2

theorem signed (d u v : ℝ) : -d * value P d u v = 2 * (C P d u v - I P d u v) := by
  have e (p : ℕ) : -d * exposure u v (pooled P d u) p = weight P d u v p := by
    unfold weight exposure share
    rw [mul_sum]
    refine sum_congr rfl fun k _ => ?_
    split <;> ring
  rw [value,response,mul_sum,C,I,← sub_div,mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0),
    ← sum_sub_distrib]
  refine sum_congr rfl fun p _ => ?_
  rw [mul_left_comm,e,classify P,sub_mul]

theorem contrasts (u v : ℝ) :
    value P 1 u v = 2 * (I P 1 u v - C P 1 u v) ∧
    value P (-1) u v = 2 * (C P (-1) u v - I P (-1) u v) := by
  constructor
  · linarith only [signed P 1 u v]
  · linarith only [signed P (-1) u v]

/-- Deviation in the subtotal of identity and cycles, with reference b per element. -/
def subtotal (d u v b : ℝ) := (I P d u v - b) + 2 * (C P d u v - b)

theorem recover (u v a b : ℝ) :
    3 * (I P 1 u v - a) = subtotal P 1 u v a + value P 1 u v ∧
    6 * (C P (-1) u v - b) = 2 * subtotal P (-1) u v b + value P (-1) u v := by
  obtain ⟨hp,hn⟩ := contrasts P u v
  unfold subtotal
  rw [hp,hn]
  constructor <;> ring

theorem excess {u v a b B : ℝ} (h : B < bill P u v)
    (hp : -B ≤ subtotal P 1 u v a) (hn : -B/2 ≤ subtotal P (-1) u v b) :
    a < I P 1 u v ∧ b < C P (-1) u v := by
  obtain ⟨hl,hr⟩ := lt_min_iff.mp h
  obtain ⟨hi,hc⟩ := recover P u v a b
  constructor <;> linarith only [hl,hr,hi,hc,hp,hn]

/-- An upper bound for just one of the two contrasts pays for the full area. -/
theorem sufficient {u v B : ℝ} (hu : 0 ≤ u) (hv : u ≤ v)
    (h : 2 * (I P 1 u v - C P 1 u v) ≤ B ∨
      2 * (C P (-1) u v - I P (-1) u v) ≤ B) :
    area P u v ≤ B + allowance := by
  have hmin : bill P u v ≤ B := by
    rw [bill,(contrasts P u v).1,(contrasts P u v).2,min_le_iff]
    exact h
  linarith only [hmin,(band P hu hv).1]

/-- The subtotal for both shares depends only on the unpainted prime weights. -/
def plain (u v : ℝ) := ∑ p ∈ indices (s u v),
    (green P p / 2 + turn P p) * exposure u v (fun _ => 1) p

theorem reunite (u v : ℝ) :
    I P 1 u v + 2 * C P 1 u v + (I P (-1) u v + 2 * C P (-1) u v) = plain P u v := by
  unfold I C plain
  rw [sum_div,sum_div,sum_div,sum_div,mul_sum,mul_sum,← sum_add_distrib,
    ← sum_add_distrib,← sum_add_distrib]
  refine sum_congr rfl fun p _ => ?_
  rw [← split_weight P u v p]
  ring

theorem balance (u v a b : ℝ) :
    3 * ((I P 1 u v - a) + (C P (-1) u v - b)) =
      (plain P u v - 3 * (a+b)) + value P 1 u v + value P (-1) u v / 2 := by
  rw [← reunite P u v,(contrasts P u v).1,(contrasts P u v).2]
  ring

/-- A single unpainted deficit bound suffices to find a positive direction. -/
theorem one_side {u v a b B η : ℝ} (h : B < bill P u v)
    (ht : -η ≤ plain P u v - 3 * (a+b)) :
    B/4 - η/6 < I P 1 u v - a ∨ B/4 - η/6 < C P (-1) u v - b := by
  obtain ⟨hl,hr⟩ := lt_min_iff.mp h
  by_contra! hh
  linarith only [balance P u v a b,hl,hr,ht,hh.1,hh.2]

theorem price_of_caps {u v a b L η : ℝ} (hu : 0 ≤ u) (hv : u ≤ v)
    (ht : -η ≤ plain P u v - 3 * (a+b))
    (hi : I P 1 u v - a ≤ L) (hc : C P (-1) u v - b ≤ L) :
    area P u v ≤ 4 * L + 2 * η / 3 + allowance := by
  have hx := (band P hu hv).1
  rw [bill,le_min_iff] at hx
  linarith only [balance P u v a b,hi,hc,ht,hx.1,hx.2]

#print axioms reunite
#print axioms balance
#print axioms one_side
#print axioms price_of_caps
#print axioms nonneg
#print axioms cover
#print axioms weight_nonneg
#print axioms split_weight
#print axioms signed
#print axioms contrasts
#print axioms recover
#print axioms excess
#print axioms sufficient
end GreenInsideClasses
