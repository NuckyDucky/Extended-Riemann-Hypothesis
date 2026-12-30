module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-! ## A width calculation that keeps the cutoff fixed

The term log(k²) needs no shift by A. The function (log x)^4 / x is
nonincreasing for log x ≥ 4. We prove this by the elementary log tangent
inequality and give an explicit admissible cutoff.
-/

@[expose] public section
noncomputable section
namespace PrimeOrb.Envelope
open Real

def width (q x : ℝ) := q * (4 * log x)^4

def Good (q c L : ℝ) : Prop :=
  1 ≤ L ∧ ∀ x : ℝ, L ≤ x → width q x ≤ (c / 2)*x ∧ 2*log x ≤ (c / 2)*x

def before (c C A L : ℝ) := C + log 2 + c * (A + L)

def tail (c L : ℝ) := min (2 * log L) (max 0 (2*log (4/c)-2))

def charge (q c C A L : ℝ) :=
  C + log 2 + width q (max A L) + tail c L

/-- The threshold for comparing both terms with the line of slope c/2.
The estimate is valid for all larger thresholds as well. -/
def threshold (q c : ℝ) := max 1 ((2 * 32^4 * q / c)^2)

theorem good {q c : ℝ} (hq : 1 ≤ q) (hc : 0 < c) :
    Good q c (threshold q c) := by
  refine ⟨le_max_left _ _,fun x hx => ?_⟩
  have h := max_le_iff.mp hx
  have hx₁ : 1 ≤ x := h.1
  have hlog := log_nonneg hx₁
  let u := exp (log x / 8)
  have hu : 1 ≤ u := one_le_exp_iff.mpr (by positivity)
  have hu8 : u^8 = x := by
    unfold u
    rw [← Real.exp_natCast_mul,show (↑(8:ℕ):ℝ)*(log x/8) = log x by norm_num; ring,
        exp_log (by linarith)]
  have hq' : 0 < q := by linarith
  have hu4 : 0 < u^4 := by positivity
  have hcut : 2 * 32^4 * q / c ≤ u^4 := by
    apply le_of_sq_le_sq _ hu4.le
    rw [← pow_mul]
    change _ ≤ u^8
    rw [hu8]
    exact h.2
  have scale := (div_le_iff₀ hc).mp hcut
  have cost : q * (32*u)^4 ≤ c/2*x := by
    rw [← hu8]
    linear_combination (u^4 / 2)*scale
  have small : 4 * log x ≤ 32*u := by
    have fit : log x / 8 + 1 ≤ u := Real.add_one_le_exp _
    linarith only [fit]
  constructor
  · exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) small 4) hq'.le).trans cost
  · refine le_trans ?_ cost
    have hu' : 32*u ≤ (32*u)^4 := le_self_pow₀ (by linarith) (by decide)
    exact le_trans (by linarith only [small,hlog]) (hu'.trans
      (le_mul_of_one_le_left (pow_nonneg (by linarith) _) hq))

/-- Ratio monotonicity above exp 4 without differentiating. -/
theorem quartic {t x : ℝ} (ht : 0 < t) (ht₄ : 4 ≤ log t) (hx : t ≤ x) :
    (log x)^4 ≤ (x / t) * (log t)^4 := by
  have hp := ht.trans_le hx
  have hpos : 0 < log t := by linarith
  have hl := log_le_log ht hx
  have hr := (one_le_div hpos).mpr hl
  have pr : 0 < log x / log t := lt_of_lt_of_le zero_lt_one hr
  have tangent := log_le_sub_one_of_pos pr
  have base := mul_le_mul_of_nonneg_right ht₄ (sub_nonneg.mpr hr)
  have hmul : log t * (log x/log t) = log x := by field_simp
  rw [mul_sub,mul_one,mul_sub,hmul,mul_one] at base
  have h : (log x / log t)^4 ≤ x/t := by
    apply (log_le_log_iff (pow_pos pr _) (div_pos hp ht)).mp
    rw [log_pow,log_div hp.ne' ht.ne']
    norm_num
    linarith only [tangent,base]
  rw [div_pow] at h
  exact (div_le_iff₀ (pow_pos hpos _)).mp h

theorem positive {q c C A L : ℝ} (hq : 0 ≤ q) (hC : 0 ≤ C) (h : Good q c L) :
    0 ≤ charge q c C A L := by
  have hl := log_nonneg h.1
  have h2 := log_nonneg (by norm_num : (1:ℝ) ≤ 2)
  have hn : 0 ≤ tail c L := le_min (by positivity) (le_max_left _ _)
  unfold charge width
  positivity

theorem head {q c A L k : ℝ} (hq : 0 ≤ q) (ha : 1 ≤ A)
    (hl : Good q c L) (ht : 4 ≤ log (max A L)) (hk : 1 ≤ k) :
    width q (k+A) ≤ width q (max A L) + c/2*k := by
  let t := max A L
  have ht₁ : 1 ≤ t := ha.trans (le_max_left _ _)
  have ht' : 0 < t := zero_lt_one.trans_le ht₁
  have hka : 1 ≤ k+A := by linarith
  have w : width q (k+A) ≤ width q (k+t) := by
    have hw : log (k+A) ≤ log (k+t) :=
      log_le_log (by linarith) (add_le_add le_rfl (le_max_left _ _))
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (mul_nonneg (by norm_num) (log_nonneg hka))
        (mul_le_mul_of_nonneg_left hw (by norm_num)) 4) hq
  have ratio := quartic ht' ht (show t ≤ k+t by linarith)
  have cost := (hl.2 t (le_max_right _ _)).1
  have slope : width q (k+t) ≤ (k+t)/t * width q t := by
    unfold width
    linear_combination (q * 4^4)*ratio
  calc
    _ ≤ _ := w
    _ ≤ _ := slope
    _ = width q t + (k/t)*width q t := by field_simp; ring
    _ ≤ width q t + (k/t)*(c/2*t) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left cost (div_nonneg (by linarith) ht'.le))
    _ = _ := by change _ = width q t + c/2*k; field_simp

theorem unshifted {q c L k : ℝ} (hc : 0 < c) (hl : Good q c L) (hk : 1 ≤ k) :
    log (k^2) ≤ c/2*k + tail c L := by
  rw [log_pow]
  norm_num
  have hk' : 0 < k := by linarith
  rw [tail,add_min]
  apply le_min
  · rcases le_total L k with h|h
    · linarith only [(hl.2 k h).2, log_nonneg hl.1]
    · linarith only [log_le_log hk' h, mul_pos hc hk']
  · have tangent := log_le_sub_one_of_pos (show 0 < k / (4/c) by positivity)
    rw [log_div hk'.ne' (by positivity),div_div_eq_mul_div] at tangent
    linarith only [tangent,le_max_right (0:ℝ) (2 * log (4/c)-2)]

theorem fits {q c A L : ℝ} (C : ℝ) (hq : 0 ≤ q) (hc : 0 < c)
    (ha : 1 ≤ A) (hl : Good q c L) (ht : 4 ≤ log (max A L)) :
    ∀ k : ℝ, 1 ≤ k → C + width q (k+A) + log 2 + log (k^2) ≤
      c*k + charge q c C A L := by
  intro k hk
  unfold charge
  linear_combination head hq ha hl ht hk + unshifted hc hl hk

/-- The old and new slack are compared at the very same A and L. -/
theorem saving {q c A L : ℝ} (C : ℝ) (hc : 0 < c) (ha : 1 ≤ A) (hl : Good q c L) :
    charge q c C A L + c*A/2 ≤ before c C A L := by
  have w := (hl.2 (max A L) (le_max_right _ _)).1
  have l := (hl.2 L le_rfl).2
  have t : tail c L ≤ 2 * log L := min_le_left _ _
  have hm : max A L ≤ A+L := max_le (by linarith [hl.1]) (by linarith)
  unfold charge before
  linarith only [t,l,w,mul_le_mul_of_nonneg_left hm hc.le]

#print axioms good
#print axioms quartic
#print axioms positive
#print axioms fits
#print axioms saving
end PrimeOrb.Envelope
