import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Use the closed expression of Liu, hexagon:2612.04369v1, Lemma 115.A,
for the weight in (1), and the common cutoff of (2). This file starts
from that expression. It proves no prime estimate.
-/
noncomputable section
namespace Scott.Endpoint
open Real Finset

def low (y : ℝ) := 3*y - 4/3*y^2 + y^3/4
def high (y : ℝ) := 4 - (log y + 25/12)/y
def F (y : ℝ) := if y ≤ 1 then low y else high y
def K (X p : ℝ) := (4 - F (X/p))/p

theorem low_inc {x y : ℝ} (hx : 0 < x) (h : x ≤ y) (hy : y ≤ 1) :
    low x ≤ low y := by
  have h₁ : 0 ≤ 3 - 4/3*(y+x) + (x^2+x*y+y^2)/4 := by
    have hp := mul_pos hx (hx.trans_le h)
    nlinarith [sq_nonneg x,sq_nonneg y]
  unfold low
  linarith only [mul_nonneg (sub_nonneg.mpr h) h₁]

theorem high_inc {x y : ℝ} (hx : 1 ≤ x) (h : x ≤ y) :
    high x ≤ high y := by
  have xp : 0 < x := lt_of_lt_of_le zero_lt_one hx
  have yp := xp.trans_le h
  have hl := Real.log_le_sub_one_of_pos (div_pos yp xp)
  rw [Real.log_div yp.ne' xp.ne'] at hl
  have hh := mul_le_mul_of_nonneg_right hl xp.le
  rw [sub_mul, sub_mul,div_mul_cancel₀ _ xp.ne',one_mul] at hh
  unfold high
  have ha : (log y+25/12)/y ≤ (log x+25/12)/x := by
    rw [div_le_div_iff₀ yp xp]
    linarith only [hh,mul_nonneg (sub_nonneg.mpr h) (Real.log_nonneg hx),h]
  linarith only [ha]

theorem increasing {x y : ℝ} (hx : 0 < x) (h : x ≤ y) : F x ≤ F y := by
  unfold F
  by_cases hy : y ≤ 1
  · rw [ite_eq_left (h.trans hy),ite_eq_left hy]
    exact low_inc hx h hy
  rw [ite_eq_right hy]
  by_cases h₀ : x ≤ 1
  · rw [ite_eq_left h₀]
    have hone : low 1 = high 1 := by unfold low high; rw [log_one]; norm_num
    exact (low_inc hx h₀ le_rfl).trans (hone.le.trans (high_inc le_rfl (le_of_not_ge hy)))
  rw [ite_eq_right h₀]
  exact high_inc (le_of_not_ge h₀) h

theorem decreasing {x y p : ℝ} (hp : 0 < p) (hx : 0 < x) (h : x ≤ y) :
    K y p ≤ K x p := by
  unfold K
  have hF := increasing (div_pos hx hp) (div_le_div_of_nonneg_right h hp.le)
  exact div_le_div_of_nonneg_right (sub_le_sub_left hF _) hp.le

variable {G : Type} (a : G → ℕ → ℝ)
def reading (m q : ℕ) (c : G) (v : ℝ) :=
  ∑ p ∈ (range ((q*m^2)^2+1)).filter Nat.Prime,
    a c p * log p * (K ((m:ℝ)^2) p - K (v*(m:ℝ)^2) p)

theorem inc (ha : ∀ c p, Nat.Prime p → 0 ≤ a c p)
    {m : ℕ} (hm : 0 < m) (q : ℕ) (c : G) {v w : ℝ} (hv : 0 < v) (h : v ≤ w) :
    reading a m q c v ≤ reading a m q c w := by
  apply Finset.sum_le_sum
  intro p hp
  have ht := (mem_filter.mp hp).2
  have h₁ : (1:ℝ) ≤ p := by exact_mod_cast ht.one_lt.le
  have h₂ : (0:ℝ) < p := lt_of_lt_of_le zero_lt_one h₁
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (ha c p ht) (log_nonneg h₁))
  apply sub_le_sub_left
  exact decreasing h₂ (by positivity) (mul_le_mul_of_nonneg_right h (sq_nonneg _))

def lo (m q : ℕ) : ℝ := q*(1-6/(m:ℝ))
def hi (m q : ℕ) : ℝ := q*(1-4/(m:ℝ))

theorem endpoints {m q : ℕ} (hm : 6 < m) (hq : 0 < q) :
    0 < lo m q ∧ lo m q ≤ hi m q := by
  have h : (6:ℝ) < m := by exact_mod_cast hm
  have h₀ : (0:ℝ) < m := by linarith
  constructor
  · exact mul_pos (by positivity) (sub_pos.mpr ((div_lt_one h₀).mpr h))
  · exact mul_le_mul_of_nonneg_left (sub_le_sub_left
      (div_le_div_of_nonneg_right (by norm_num : (4:ℝ) ≤ 6) h₀.le) _) (by positivity)

/-- R can include the main term and any fixed uniform allowance. -/
theorem common_endpoint (ha : ∀ c p, Nat.Prime p → 0 ≤ a c p)
    {m q : ℕ} (hm : 6 < m) (hq : 0 < q) (R : ℝ) :
    (∀ c, ∃ v ∈ Set.Icc (lo m q) (hi m q), reading a m q c v ≤ R) ↔
      (∀ c, reading a m q c (lo m q) ≤ R) := by
  obtain ⟨hp,he⟩ := endpoints hm hq
  constructor
  · intro h c
    obtain ⟨v,hv,hb⟩ := h c
    exact (inc a ha (by omega : 0 < m) q c hp hv.1).trans hb
  · exact fun h c => ⟨_,⟨le_rfl,he⟩,h c⟩

theorem synchronize (ha : ∀ c p, Nat.Prime p → 0 ≤ a c p)
    {m q : ℕ} (hm : 6 < m) (hq : 0 < q) (R : ℝ) :
    (∀ c, ∃ v ∈ Set.Icc (lo m q) (hi m q), reading a m q c v ≤ R) ↔
      (∃ v ∈ Set.Icc (lo m q) (hi m q), ∀ c, reading a m q c v ≤ R) := by
  constructor
  · intro h
    exact ⟨lo m q,⟨le_rfl,(endpoints hm hq).2⟩,(common_endpoint a ha hm hq R).mp h⟩
  · rintro ⟨v,hv,h⟩ c
    exact ⟨v,hv,h c⟩

#print axioms increasing
#print axioms inc
#print axioms common_endpoint
#print axioms synchronize
end Scott.Endpoint
