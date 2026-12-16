import CylinderRankBounds

/-! The discrepancy of the two parity estimates is a positive Euler
sum supported above W. Moving the real centre right decreases that
sum at an explicit common rate for all odd primes through W. -/
noncomputable section
namespace FieldTarget.RankPaint
open Newton Finset
open scoped Classical Polynomial

def separation (W : ℕ) := Real.log ((W+1:ℕ):ℝ) - Real.log (W:ℝ)

theorem separation_pos {W : ℕ} (hw : 0 < W) : 0 < separation W :=
  sub_pos.mpr (Real.log_lt_log (by positivity) (by push_cast; linarith))

variable (L : Type) [Field L] [NumberField L]

def width (a : ℝ) (t W : ℕ) (p : Nat.Primes) :=
  estimate L a t (W+1) p - estimate L a t W p

def widthEntry (a : ℝ) (t W : ℕ) (p : Nat.Primes) (v : Sites L) :=
  (part L a t (basisAt t (W+1) p) v - part L a t (basisAt t W p) v) /
    (amplitude a t p)^2

theorem width_sum {a : ℝ} (ha : 1 < a) {t : ℕ} (ht : 0 < t) (W : ℕ) (p : Nat.Primes) :
    HasSum (widthEntry L a t W p) (width L a t W p) := by
  rw [width,estimate,estimate,← sub_div]
  exact ((part_sum L ha ht _).sub (part_sum L ha ht _)).div_const _

theorem width_zero {t W : ℕ} (ht : 0 < t) {p : Nat.Primes} (hp : p.val ≤ W)
    {v : Sites L} (hv : integerAt L v ≤ W) (a : ℝ) :
    widthEntry L a t W p v = 0 := by
  rw [widthEntry,exact_inside L a ht (hp.trans (Nat.le_succ W)) _ (hv.trans (Nat.le_succ W)),
    exact_inside L a ht hp _ hv,sub_self,zero_div]

theorem width_pos {t W : ℕ} (ht : 0 < t) {p : Nat.Primes} (hp : p.val ≤ W)
    (ho : Odd (W-p.val)) (a : ℝ) (v : Sites L) : 0 ≤ widthEntry L a t W p v := by
  rcases le_or_gt (integerAt L v) W with hv|hv
  · exact le_of_eq (width_zero L ht hp hv a).symm
  have hl := basis_sign ht (W:=W) (p:=p.val) (mem_Icc.mpr ⟨p.property.two_le,hp⟩) hv
  rw [ho.neg_one_pow,neg_one_mul,neg_nonneg] at hl
  have hu : 0 ≤ (basisAt t (W+1) p).eval (point t (integerAt L v)) := by
    rcases eq_or_lt_of_le (show W+1 ≤ integerAt L v from hv) with h|h
    · rw [basisAt,Lagrange.eval_basis_of_ne (s:=grid (W+1)) (v:=point t)
        (by omega : p.val ≠ integerAt L v) (mem_Icc.mpr ⟨integer_ge L v,h.ge⟩)]
    have h' := basis_sign ht (W:=W+1) (p:=p.val)
      (mem_Icc.mpr ⟨p.property.two_le,by omega⟩) h
    rw [show W+1-p.val = W-p.val+1 by omega,ho.add_one.neg_one_pow,one_mul] at h'
    exact h'
  exact div_nonneg (sub_nonneg.mpr
    (mul_le_mul_of_nonneg_left (hl.trans hu) (part_factor_nonneg L a t v))) (sq_nonneg _)

theorem width_scale (a : ℝ) (t W : ℕ) (p : Nat.Primes) (v : Sites L) :
    widthEntry L a t W p v =
      Real.exp (-(a-2)*(siteRate L v - logp p)) * widthEntry L 2 t W p v := by
  have hm : Newton.mass L a (sitesEquiv L v) =
      Real.exp (-(a-2)*siteRate L v) * Newton.mass L 2 (sitesEquiv L v) := by
    rw [Newton.mass,Newton.mass,siteRate,mul_left_comm,← Real.exp_add]
    congr 2
    ring
  have he : (amplitude a t p)^2 =
      Real.exp (-(a-2)*logp p) * (amplitude 2 t p)^2 := by
    rw [amplitude,amplitude,mul_pow,mul_pow,mul_left_comm]
    congr 1
    rw [pow_two,pow_two,← Real.exp_add,← Real.exp_add,← Real.exp_add]
    congr 1
    ring
  rw [widthEntry,widthEntry,part,part,part,part,hm,he,
    show -(a-2)*(siteRate L v - logp p) = -(a-2)*siteRate L v - -(a-2)*logp p by ring,
    Real.exp_sub]
  ring

theorem width_le {a : ℝ} (ha : 2 ≤ a) {t W : ℕ} (ht : 0 < t)
    {p : Nat.Primes} (hp : p.val ≤ W) (ho : Odd (W-p.val)) :
    width L a t W p ≤ Real.exp (-(a-2)*separation W) * width L 2 t W p := by
  refine hasSum_le (fun v => ?_) (width_sum L (by linarith : 1 < a) ht W p)
    ((width_sum L (by norm_num : (1:ℝ) < 2) ht W p).mul_left _)
  rcases le_or_gt (integerAt L v) W with hv|hv
  · rw [width_zero L ht hp hv,width_zero L ht hp hv,mul_zero]
  have h₁ : Real.log ((W+1:ℕ):ℝ) ≤ Real.log (integerAt L v:ℝ) :=
    Real.log_le_log (by positivity) (by exact_mod_cast show W+1 ≤ integerAt L v from hv)
  have h₂ : logp p ≤ Real.log (W:ℝ) :=
    Real.log_le_log (by exact_mod_cast p.property.pos) (by exact_mod_cast hp)
  rw [width_scale]
  refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (width_pos L ht hp ho 2 v)
  rw [separation,log_integer]
  exact mul_le_mul_of_nonpos_left (sub_le_sub h₁ h₂) (by linarith)

end FieldTarget.RankPaint
open FieldTarget.RankPaint
#print axioms width_pos
#print axioms width_scale
#print axioms width_le
