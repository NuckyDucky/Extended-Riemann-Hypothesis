import TurnTent

/-!
Recover the integrated prime excess over one log interval from the earlier
tent readings. The terminal row is retained, with its sign. The arithmetic
weights may be arbitrary. No distribution or zero hypothesis occurs.
-/

noncomputable section
namespace FieldTarget.CylinderThesis.TurnResolvent
open Finset TurnPulse

/-- The first difference of two hinges, saturated at height 1-r. -/
def cap (r z : ℝ) := max 0 (z-r) - max 0 (z-1)

theorem low {r z : ℝ} (hr : r ≤ 1) (hz : z ≤ r) : cap r z = 0 := by
  rw [cap, max_eq_left (sub_nonpos.mpr hz),
    max_eq_left (sub_nonpos.mpr (hz.trans hr)), sub_self]

theorem high {r z : ℝ} (hr : r ≤ 1) (hz : 1 ≤ z) : cap r z = 1-r := by
  rw [cap, max_eq_right (sub_nonneg.mpr (hr.trans hz)),
    max_eq_right (sub_nonneg.mpr hz)]
  ring

theorem middle {z r : ℝ} (hz : z ≤ 1) : cap r z = max 0 (z-r) := by
  rw [cap, max_eq_left (sub_nonpos.mpr hz), sub_zero]

/-- Exact factorization of the project's original overlap kernel. -/
theorem difference {r : ℝ} (hr : 0 ≤ r) (hr1 : r ≤ 1) (z : ℝ) :
    tent r z = cap r z - cap r (r*z) := by
  rcases le_total z 1 with h | h
  · have h1 : r*z ≤ r := by nlinarith
    have h2 : z-r ≤ 1-r*z := by linarith
    rw [tent, min_eq_left h2, middle h, low hr1 h1, sub_zero]
  · have h1 : r ≤ r*z := by nlinarith
    have h2 : 1-r*z ≤ z-r := by linarith
    rw [tent, min_eq_right h2, high hr1 h]
    rcases le_total (r*z) 1 with h3 | h3
    · rw [max_eq_right (sub_nonneg.mpr h3), middle h3,
          max_eq_right (sub_nonneg.mpr h1)]
      ring
    · rw [high hr1 h3, max_eq_left (sub_nonpos.mpr h3), sub_self]

/-- At scale h^2 take r = q^2. The slope b is beta/6 for Liu's cubic. -/
def area (S : Finset ℕ) (w : ℕ → ℝ) (q b h : ℝ) :=
  ((∑ p ∈ S, w p * cap (q^2) (h^2 / (p:ℝ))) - b*h^2) / h

def reading (S : Finset ℕ) (w : ℕ → ℝ) (q b h : ℝ) :=
  ((∑ p ∈ S, w p * tent (q^2) (h^2 / (p:ℝ))) - b*(1-q^2)*h^2) / h

theorem step (S : Finset ℕ) (w : ℕ → ℝ) {q : ℝ} (hq : 0 < q) (hq1 : q < 1)
    (b h : ℝ) (hh : 0 < h) :
    reading S w q b h = area S w q b h - q * area S w q b (q*h) := by
  have h2 : q^2 ≤ 1 := by nlinarith
  have one (p : ℕ) : w p * tent (q^2) (h^2 / (p:ℝ)) =
      w p * cap (q^2) (h^2 / (p:ℝ)) - w p * cap (q^2) ((q*h)^2 / (p:ℝ)) := by
    rw [difference (sq_nonneg q) h2, mul_sub, mul_pow, mul_div_assoc]
  unfold reading area
  simp_rw [one]
  rw [sum_sub_distrib]
  field_simp
  ring

/-- Every terminal value is explicit once all primes have left the window. -/
theorem endpoint (S : Finset ℕ) (w : ℕ → ℝ) {q : ℝ} (hq : 0 < q) (hq1 : q < 1)
    (b h : ℝ) (hh : 0 < h)
    (hend : ∀ p ∈ S, h^2 / (p:ℝ) ≤ q^2) :
    area S w q b h = -b*h := by
  have hz : (∑ p ∈ S, w p * cap (q^2) (h^2 / (p:ℝ))) = 0 := by
    refine sum_eq_zero fun p hp => ?_
    rw [low (by nlinarith : q^2 ≤ 1) (hend p hp), mul_zero]
  rw [area, hz]
  field_simp
  ring

theorem past (S : Finset ℕ) (w : ℕ → ℝ) {q : ℝ} (hq : 0 < q) (hq1 : q < 1)
    (b h : ℝ) (hh : 0 < h) (n : ℕ) :
    (∑ j ∈ range n, q^j * reading S w q b (q^j*h)) =
      area S w q b h - q^n * area S w q b (q^n*h) := by
  let f : ℕ → ℝ := fun j => area S w q b (q^j*h)
  have h0 : f 0 = area S w q b h := by simp [f]
  rw [← h0]
  refine Eq.trans ?_ (TurnStack.telescope q f n)
  refine sum_congr rfl fun j _ => ?_
  dsimp [f]
  rw [step S w hq hq1 b _ (by positivity), pow_succ', mul_assoc q (q ^ j) h]

theorem recover (S : Finset ℕ) (w : ℕ → ℝ) {q : ℝ} (hq : 0 < q) (hq1 : q < 1)
    (b h : ℝ) (hh : 0 < h) (n : ℕ)
    (hend : ∀ p ∈ S, (q^n*h)^2 / (p:ℝ) ≤ q^2) :
    area S w q b h =
      (∑ j ∈ range n, q^j * reading S w q b (q^j*h)) - b*(q^n)^2*h := by
  rw [past S w hq hq1 b h hh n, endpoint S w hq hq1 b _ (by positivity) hend]
  ring

/-- Only the upper estimates enter. Negative readings may be arbitrarily large. -/
theorem upper (S : Finset ℕ) (w : ℕ → ℝ) {q : ℝ} (hq : 0 < q) (hq1 : q < 1)
    (b h : ℝ) (hh : 0 < h) (n : ℕ)
    (hend : ∀ p ∈ S, (q^n*h)^2 / (p:ℝ) ≤ q^2) (hb : 0 ≤ b)
    (B : ℝ) (hB : 0 ≤ B)
    (hread : ∀ j ∈ range n, reading S w q b (q^j*h) ≤ B) :
    area S w q b h ≤ B/(1-q) := by
  have hu : 0 ≤ B/(1-q) := div_nonneg hB (sub_nonneg.mpr hq1.le)
  have he : B/(1-q) - q*(B/(1-q)) = B := by
    have hne := sub_pos.mpr hq1
    field_simp
  have ht := TurnStack.telescope q (fun _ => B/(1-q)) n
  simp only [he] at ht
  rw [recover S w hq hq1 b h hh n hend]
  calc
    _ ≤ ∑ j ∈ range n, q^j * reading S w q b (q^j*h) := sub_le_self _ (by positivity)
    _ ≤ ∑ j ∈ range n, q^j * B :=
      sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (hread j hj) (by positivity)
    _ = B/(1-q) - q^n*(B/(1-q)) := ht
    _ ≤ B/(1-q) := sub_le_self _ (by positivity)

/-- The opposite orientation of the old three-term stencil. -/
theorem factor (q l m u : ℝ) :
    (q*u-m) - q*(q*m-l) = -TurnStack.stencil q l m u := by
  unfold TurnStack.stencil
  ring

theorem ratio {r : ℝ} (hr : 0 ≤ r) :
    1/4 - r/(1+r)^2 = (1-r)^2 / (4*(1+r)^2) := by
  field_simp
  ring

theorem chosen :
    (15/16 : ℝ)/(1+15/16)^2 = 240/961 ∧ (1/4 : ℝ) - 240/961 = 1/3844 := by
  norm_num

#print axioms difference
#print axioms step
#print axioms endpoint
#print axioms past
#print axioms recover
#print axioms upper
#print axioms factor
#print axioms ratio
#print axioms chosen
end FieldTarget.CylinderThesis.TurnResolvent
