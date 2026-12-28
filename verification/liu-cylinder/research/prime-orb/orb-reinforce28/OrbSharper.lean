module

public import OrbSlope

/-! ## A tighter comparison for exactly the same allowance

Look at the smaller argument max (A / exp ((1-r)*q)) L. It still lies
above the cutoff. The fourth power of the ratio of the two logs, plus
a small payment for the unshifted term, fits into the factor of two
in Good. This works for every degree and every admissible cutoff.
-/

@[expose] public section
noncomputable section
namespace PrimeOrb.Envelope
open Real

def fraction : ℝ := 840897/1000000

def gain (q : ℝ) : ℝ := 2 * (exp q - exp (fraction*q))

theorem fraction_fit : 1/fraction ^ 4 + 1/128000000 ≤ (2:ℝ) := by
  norm_num [fraction]

theorem gain_leads {q : ℝ} (hq : 1000000 ≤ q) : exp q ≤ gain q := by
  have h₂ : 2 ≤ exp (q-fraction*q) :=
    le_trans (by unfold fraction; linarith only [hq]) (Real.add_one_le_exp _)
  rw [exp_sub,le_div_iff₀ (exp_pos _)] at h₂
  unfold gain
  linarith only [h₂]

theorem price_at_smaller {q c A L r : ℝ}
    (hq : 1000000 ≤ q) (ha : exp q ≤ A) (hl : Good q c L)
    (hr : 0 < r) (hr' : r ≤ 1) (hbig : 1 ≤ r*q)
    (hfit : 1/r^4 + 1/128000000 ≤ 2) :
    width q (max A L) + tail c L ≤ c * max (A / exp (q-r*q)) L := by
  let t := exp (q-r*q)
  let y := max (A/t) L
  let x := max A L
  have hq' : 0 < q := by linarith
  have ht : 1 ≤ t := one_le_exp_iff.mpr (sub_nonneg.mpr
    (mul_le_of_le_one_left hq'.le hr'))
  have ht' : 0 < t := zero_lt_one.trans_le ht
  have hyL : L ≤ y := le_max_right _ _
  have hy : exp (r*q) ≤ y := by
    refine le_trans ((le_div_iff₀ ht').mpr ?_) (le_max_left _ _)
    unfold t
    rwa [← exp_add, add_sub_cancel]
  have ylog : r*q ≤ log y := (le_log_iff_exp_le (zero_lt_one.trans_le
    (hl.1.trans hyL))).mpr hy
  have y1 := hbig.trans ylog
  have x1 : 1 ≤ x := hl.1.trans (le_max_right _ _)
  have xy : x ≤ y*t := by
    apply max_le
    · exact (div_le_iff₀ ht').mp (le_max_left _ _)
    · exact hyL.trans (le_mul_of_one_le_right (by linarith [hl.1]) ht)
  have rel := log_le_log (zero_lt_one.trans_le x1) xy
  have yp := zero_lt_one.trans_le (hl.1.trans hyL)
  rw [log_mul yp.ne' ht'.ne',show log t = q-r*q from log_exp _] at rel
  have hratio : log x ≤ log y / r := by
    rw [le_div_iff₀ hr]
    have hr₀ := sub_nonneg.mpr hr'
    linear_combination r * rel + (1-r) * ylog
  have hp := pow_le_pow_left₀ (log_nonneg x1) hratio 4
  rw [div_pow, le_div_iff₀ (pow_pos hr _)] at hp
  have cost : width q x ≤ 1/r^4 * width q y := by
    rw [div_mul_eq_mul_div,one_mul,le_div_iff₀ (pow_pos hr _)]
    unfold width
    linear_combination (q*4^4) * hp
  have fee : tail c L ≤ 1/128000000 * width q y := by
    have h₁ := log_le_log (zero_lt_one.trans_le hl.1) hyL
    have h₂ := le_self_pow₀ y1 (show 4 ≠ 0 by decide)
    have h₃ := mul_le_mul_of_nonneg_right hq (pow_nonneg (show 0 ≤ log y by linarith) 4)
    have h₄ : tail c L ≤ 2*log L := min_le_left _ _
    unfold width
    linarith only [h₁,h₂,h₃,h₄]
  have pos : 0 ≤ width q y := by unfold width; positivity
  have rate := (hl.2 y hyL).1
  change width q x + tail c L ≤ c*y
  linear_combination cost + fee + width q y * hfit + 2 * rate

theorem saving_at {q c A L : ℝ} (C : ℝ) (hq : 1000000 ≤ q)
    (ha : exp q ≤ A) (hl : Good q c L) :
    charge q c C A L + c * (A + L - max (A / exp (q-fraction*q)) L) ≤
      before c C A L := by
  have h := price_at_smaller hq ha hl (by norm_num [fraction] : 0 < fraction)
    (by norm_num [fraction]) (by unfold fraction; linarith) fraction_fit
  unfold charge before
  linear_combination h

theorem sharper {q c A L : ℝ} (C : ℝ) (hq : 1000000 ≤ q)
    (hc : 0 < c) (ha : exp q ≤ A) (hl : Good q c L) :
    charge q c C A L + c * gain q / 2 ≤ before c C A L := by
  let t := exp (q-fraction*q)
  have ht : 1 ≤ t := one_le_exp_iff.mpr (by unfold fraction; linarith)
  have loss : max (A/t) L ≤ A - exp q + exp (fraction*q) + L := by
    have Δ : (A-exp q)/t ≤ A-exp q :=
      div_le_self (sub_nonneg.mpr ha) ht
    have eq : exp q/t = exp (fraction*q) := by
      unfold t
      rw [← exp_sub,sub_sub_cancel]
    rw [sub_div,eq] at Δ
    exact max_le (by linarith [hl.1]) (by linarith [exp_pos (fraction*q)])
  have h : gain q / 2 ≤ A + L - max (A/t) L := by
    unfold gain
    linarith only [loss]
  exact le_trans (add_le_add le_rfl (by
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left h hc.le)) (saving_at C hq ha hl)

#print axioms fraction_fit
#print axioms gain_leads
#print axioms price_at_smaller
#print axioms saving_at
#print axioms sharper
end PrimeOrb.Envelope
