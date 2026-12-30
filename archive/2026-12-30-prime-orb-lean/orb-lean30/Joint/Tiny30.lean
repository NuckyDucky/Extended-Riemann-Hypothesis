import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Data.Nat.Prime.Basic
namespace PrimeOrb.Tiny30
set_option maxRecDepth 7600
set_option maxHeartbeats 1200000
open Real
-- The same elementary gap estimate as Windows30, local to this independent check.
theorem logGap (a b : ℕ) (ha : 0 < (a : ℝ)) (hb : 0 < (b : ℝ)) (ne : a ≠ b)
    (Z : ℝ) (hz : (a : ℝ) ≤ Z) :
    1 / (Z+1) ≤ |log (a : ℝ) - log (b : ℝ)| := by
  have aux (x y : ℝ) (px : 0 < x) (py : 0 < y) (h : x+1 ≤ y) :
      1/(x+1) ≤ log y - log x := by
    have hx : 0 < x+1 := by linarith
    calc
      1/(x+1) = 1 - ((x+1)/x)⁻¹ := by rw [inv_div]; field_simp; ring
      _ ≤ log ((x+1)/x) := Real.one_sub_inv_le_log_of_pos (div_pos hx px)
      _ ≤ _ := by rw [Real.log_div hx.ne' px.ne']; linarith [Real.log_le_log hx h]
  rcases lt_or_gt_of_ne ne with h|h
  · have hab : (a : ℝ) + 1 ≤ b := by exact_mod_cast Nat.succ_le_of_lt h
    exact (one_div_le_one_div_of_le (by linarith : 0 < (a : ℝ) + 1) (by linarith : (a : ℝ)+1 ≤ Z+1)).trans
      ((aux _ _ ha hb hab).trans (by rw [abs_sub_comm]; exact le_abs_self _))
  · have hba : (b : ℝ) + 1 ≤ a := by exact_mod_cast Nat.succ_le_of_lt h
    exact (one_div_le_one_div_of_le (by linarith : 0 < (b : ℝ) + 1) (by linarith : (b : ℝ)+1 ≤ Z+1)).trans
      ((aux _ _ hb ha hba).trans (le_abs_self _))
/-- Prime-segment separation for §33.4. The closest multiple can be taken
nonnegative when comparing p < r, including k=0 itself. -/
theorem separated {p r q : ℕ} (hp : Nat.Prime p) (hr : Nat.Prime r)
    (pr : p < r) (q1 : 1 < q)
    (Z : ℝ) (cap : (r:ℝ) ≤ Z) (k : ℤ) :
    1/(Z+1) ≤ |log ((r:ℝ)/p) - (k:ℝ)*log q| := by
  have pp : (0:ℝ) < p := by exact_mod_cast hp.pos
  have rp : (0:ℝ) < r := by exact_mod_cast hr.pos
  have qp : (0:ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  rw [log_div rp.ne' pp.ne']
  by_cases pos : 0 ≤ k
  · have ne : r ≠ p*q^k.toNat := by
      intro e
      have dv : p ∣ r := by rw [e]; exact dvd_mul_right p (q^k.toNat)
      exact pr.ne (((Nat.dvd_prime hr).mp dv).resolve_left hp.ne_one)
    have h := logGap r (p*q^k.toNat) rp
      (by push_cast; exact mul_pos pp (pow_pos qp _)) ne Z cap
    have kk : ((k.toNat : ℕ) : ℝ) = (k:ℝ) := by exact_mod_cast Int.toNat_of_nonneg pos
    rw [Nat.cast_mul,Nat.cast_pow,log_mul pp.ne' (pow_pos qp _).ne',log_pow,
      kk,← sub_sub] at h
    exact h
  · have h := logGap r p rp pp pr.ne' Z cap
    have l := log_le_log pp (show (p:ℝ) ≤ r by exact_mod_cast pr.le)
    rw [abs_of_nonneg (sub_nonneg.mpr l)] at h
    have nonpos := mul_nonpos_of_nonpos_of_nonneg
      (show (k:ℝ) ≤ 0 by exact_mod_cast (le_of_not_ge pos))
      (log_nonneg (show (1:ℝ) ≤ q by exact_mod_cast q1.le))
    exact (h.trans (by linarith only [nonpos] : log (r:ℝ)-log p ≤ log (r:ℝ)-log p - (k:ℝ)*log q)).trans (le_abs_self _)

/-- Printed prime-coordinate cutoff with an explicit sufficient scale test. -/
theorem tiny_margin (Z b M h : ℝ) (z : 1 ≤ Z) (mp : 0 < M)
    (short : h ≤ 1/(4*Z)) (scale : 12*b*(Z+1) < M^100) :
    h + 6*b/M^100 < 1/(Z+1) := by
  have zp : 0 < Z := by linarith
  have a : 1/(4*Z) ≤ 1/(2*(Z+1)) :=
    one_div_le_one_div_of_le (by positivity) (by linarith)
  have c : 6*b/M^100 < 1/(2*(Z+1)) := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    linarith
  have e : 1/(2*(Z+1)) + 1/(2*(Z+1)) = 1/(Z+1) := by field_simp <;> ring
  linarith only [e,c,a,short]

theorem physical_margin {x b M : ℝ} (bp : 0 < b) (mp : 0 < M)
    (low : -log b ≤ x) :
    3/M^100 ≤ exp (x+3*b/M^100) - exp x := by
  have h := exp_le_exp.mpr low
  rw [exp_neg,exp_log bp] at h
  have h₁ := mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ 3*b/M^100)
  have h₂ := mul_le_mul_of_nonneg_left (add_one_le_exp (3*b/M^100)) (exp_pos x).le
  have eq : b⁻¹ * (3*b/M^100) = 3/M^100 := by field_simp
  rw [exp_add]
  linarith only [h₁,h₂,eq]
/-- Two extended prime segments cannot represent the same residue.
Coordinates A are arbitrary and cancel exactly. -/
theorem projected_disjoint {p r q : ℕ} (hp : Nat.Prime p) (hr : Nat.Prime r)
    (pr : p < r) (q1 : 1 < q)
    (Z : ℝ) (cap : (r:ℝ) ≤ Z) (k : ℤ) (A h d : ℝ)
    (small : h+2*d < 1/(Z+1))
    {x y : ℝ} (hx : x ∈ Set.Icc (A+log p-h-d) (A+log p+d))
    (hy : y ∈ Set.Icc (A+log r-h-d) (A+log r+d)) :
    y-x ≠ (k:ℝ) * log q := by
  intro same
  have gap := separated hp hr pr q1 Z cap k
  rw [log_div (by exact_mod_cast hr.ne_zero) (by exact_mod_cast hp.ne_zero), ← same] at gap
  exact (not_lt_of_ge gap) (abs_lt.mpr (by constructor <;> linarith [hx.1,hx.2,hy.1,hy.2]))
#print axioms projected_disjoint
#print axioms separated
#print axioms tiny_margin
#print axioms physical_margin
end PrimeOrb.Tiny30

