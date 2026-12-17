import CylinderRankParity

/-! Apply a polynomial to the untruncated Newton moments of the
Dedekind Euler product, keeping prime powers and ramified primes. -/
noncomputable section
namespace FieldTarget.RankPaint
open Newton Finset
open scoped Classical Polynomial

def momentOrder (t k : ℕ) := 6*t*(k+1)-1

theorem same_order {t : ℕ} (ht : 0 < t) (k : ℕ) :
    momentOrder t k = 2 * order t k + 1 := by
  unfold momentOrder order
  have h : 0 < 3*(k+1)*t := by positivity
  rw [show 6*t*(k+1) = 2*(3*(k+1)*t) by ring]
  omega

variable (L : Type) [Field L] [NumberField L]

def integerAt (v : Sites L) : ℕ := v.1.1.val ^ ((v.2+1)*degree L v.1)

theorem integer_ge (v : Sites L) : 2 ≤ integerAt L v :=
  v.1.1.property.two_le.trans (Nat.le_self_pow
    (Nat.ne_of_gt (Nat.mul_pos (Nat.succ_pos _) (degree_pos L v.1))) _)

theorem log_integer (v : Sites L) :
    siteRate L v = Real.log (integerAt L v : ℝ) := by
  change ((v.2:ℝ)+1)*Real.log
    (DedekindZetaZeroFree.Odlyzko.primeIdealNorm L (rationalPrimeFiberEquiv L v.1)) = _
  rw [site_norm,integerAt,Nat.cast_pow,Real.log_pow,logp]
  push_cast
  ring

def eulerRead (a : ℝ) (t : ℕ) (P : ℝ[X]) : ℝ :=
  ∑ k ∈ range (P.natDegree+1),
    P.coeff k * ((momentOrder t k).factorial:ℝ) * b L a (momentOrder t k)

def part (a : ℝ) (t : ℕ) (P : ℝ[X]) (v : Sites L) : ℝ :=
  Newton.mass L a (sitesEquiv L v) * (siteRate L v)^(6*t-1) *
    P.eval (point t (integerAt L v))

theorem part_sum {a : ℝ} (ha : 1 < a) {t : ℕ} (ht : 0 < t) (P : ℝ[X]) :
    HasSum (part L a t P) (eulerRead L a t P) := by
  have H := hasSum_sum (s := range (P.natDegree+1)) fun k _ =>
    ((sitesEquiv L).hasSum_iff.mpr (prime_moment L ha (momentOrder t k))).mul_left
      (P.coeff k * ((momentOrder t k).factorial:ℝ))
  refine H.congr_fun fun v => ?_
  rw [part,point,← log_integer,Polynomial.eval_eq_sum_range,mul_sum]
  refine sum_congr rfl fun k _ => ?_
  have hf : ((momentOrder t k).factorial:ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  have he : momentOrder t k = (6*t-1)+6*t*k := by
    unfold momentOrder
    rw [Nat.mul_add,Nat.mul_one]
    omega
  symm
  change P.coeff k * ((momentOrder t k).factorial:ℝ) *
    (Newton.mass L a (sitesEquiv L v) *
      ((siteRate L v)^(momentOrder t k) / ((momentOrder t k).factorial:ℝ))) = _
  rw [← pow_mul,show siteRate L v ^ momentOrder t k =
    siteRate L v ^ (6*t-1) * siteRate L v ^ (6*t*k) by rw [he,pow_add]]
  field_simp

theorem part_factor_nonneg (a : ℝ) (t : ℕ) (v : Sites L) :
    0 ≤ Newton.mass L a (sitesEquiv L v) * (siteRate L v)^(6*t-1) :=
  mul_nonneg (mass_pos L _ _) (pow_nonneg (site_nonneg L _) _)

end FieldTarget.RankPaint
open FieldTarget.RankPaint
#print axioms same_order
#print axioms log_integer
#print axioms part_sum
