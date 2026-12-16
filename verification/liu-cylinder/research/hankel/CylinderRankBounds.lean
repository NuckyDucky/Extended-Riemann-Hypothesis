import CylinderRankHit

/-! Simultaneous upper and lower comparisons for each prime in
the chosen interval. The estimates use the full Newton coefficients. -/
noncomputable section
namespace FieldTarget.RankPaint
open Newton Finset
open scoped Classical Polynomial

def basisAt (t W : ℕ) (p : Nat.Primes) := Lagrange.basis (grid W) (point t) p.val

variable (L : Type) [Field L] [NumberField L]

def estimate (a : ℝ) (t W : ℕ) (p : Nat.Primes) :=
  eulerRead L a t (basisAt t W p) / (amplitude a t p)^2

theorem exact_inside (a : ℝ) {t W : ℕ} (ht : 0 < t)
    {p : Nat.Primes} (hp : p.val ≤ W) (v : Sites L) (hv : integerAt L v ≤ W) :
    part L a t (basisAt t W p) v = hit L p v * (amplitude a t p)^2 := by
  rw [part,hit,basisAt]
  split
  · next he =>
    rw [prime_factor L he a ht,he,Lagrange.eval_basis_self (point_inj ht W)
      (mem_Icc.mpr ⟨p.property.two_le,hp⟩),mul_one,one_mul]
  · next he =>
    rw [Lagrange.eval_basis_of_ne (s:=grid W) (v:=point t) (Ne.symm he) (mem_Icc.mpr ⟨integer_ge L v,hv⟩),
      mul_zero,zero_mul]

theorem estimate_sign {a : ℝ} (ha : 1 < a) {t W : ℕ} (ht : 0 < t)
    {p : Nat.Primes} (hp : p.val ≤ W) :
    0 ≤ (-1:ℝ)^(W-p.val) * (estimate L a t W p - singles L p) := by
  have hs := ((part_sum L ha ht (basisAt t W p)).sub
    ((hit_sum L p).mul_right ((amplitude a t p)^2))).mul_left ((-1:ℝ)^(W-p.val))
  have hn : 0 ≤ (-1:ℝ)^(W-p.val) * (eulerRead L a t (basisAt t W p) -
      (singles L p:ℝ) * (amplitude a t p)^2) := by
    refine hasSum_le (fun v => ?_) hasSum_zero hs
    rcases le_or_gt (integerAt L v) W with hv|hv
    · rw [exact_inside L a ht hp v hv,sub_self,mul_zero]
    · have hh : hit L p v = 0 := ite_eq_right (by omega : integerAt L v ≠ p.val)
      rw [hh,zero_mul,sub_zero,part,mul_left_comm]
      exact mul_nonneg (part_factor_nonneg L a t v)
        (basis_sign ht (mem_Icc.mpr ⟨p.property.two_le,hp⟩) hv)
  apply nonneg_of_mul_nonneg_left _ (sq_pos_of_pos (amplitude_pos a t p))
  rw [estimate,mul_assoc,sub_mul,div_mul_cancel₀ _ (sq_pos_of_pos (amplitude_pos a t p)).ne']
  exact hn

theorem prime_bracket {a : ℝ} (ha : 1 < a) {t W : ℕ} (ht : 0 < t)
    {p : Nat.Primes} (hp : p.val ≤ W) (ho : Odd (W-p.val)) :
    estimate L a t W p ≤ singles L p ∧ (singles L p : ℝ) ≤ estimate L a t (W+1) p := by
  have hl := estimate_sign L ha ht hp
  have hu := estimate_sign L ha ht (hp.trans (Nat.le_succ W))
  rw [ho.neg_one_pow,neg_one_mul] at hl
  rw [show W+1-p.val = W-p.val+1 by omega,ho.add_one.neg_one_pow,one_mul] at hu
  constructor <;> linarith only [hl,hu]

end FieldTarget.RankPaint
open FieldTarget.RankPaint
#print axioms estimate_sign
#print axioms prime_bracket
