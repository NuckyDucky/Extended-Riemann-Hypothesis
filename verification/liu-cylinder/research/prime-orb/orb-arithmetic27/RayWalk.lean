import RayWindow

/-! ## Uniform cost of walking forward by any number of steps -/
noncomputable section
namespace OrbArithmetic.Sharp
open Filter Real Finset MeasureTheory
open OAI.NumberTheory.ExtendedRiemannHypothesis Primes
open scoped Classical Topology
set_option maxHeartbeats 900000
set_option maxRecDepth 6000
set_option linter.concreteInstances false

variable {M : ℕ} {h t Z : ℝ}

def beginAt (M : ℕ) := 1+4*(M:ℝ)
lemma beginAt_one (M : ℕ) : 1 ≤ beginAt M := by
  unfold beginAt;exact le_add_of_nonneg_right (by positivity)

lemma loss_shift (ht : beginAt M ≤ t) {u : ℝ} (hu : 0 ≤ u) :
    (1+u/4)*loss M (t+u) ≤ loss M t := by
  have ht0 := zero_lt_one.trans_le ((beginAt_one M).trans ht)
  have grow : (t+u)^M ≤ t^M*exp (u/4) := by
    rw [show t+u=t*(u/t+1) by field_simp;ring,mul_pow]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine (pow_le_pow_left₀ (by positivity) (add_one_le_exp (u/t)) M).trans ?_
    rw [← exp_natCast_mul,exp_le_exp,← mul_div_assoc,div_le_iff₀ ht0]
    unfold beginAt at ht
    linarith only [hu,mul_le_mul_of_nonneg_right ht hu]
  have g : 1+u/4 ≤ exp (u/4) := by rw [add_comm];exact add_one_le_exp _
  have m : (1+u/4)*(t+u)^M ≤ t^M * floorScale u := by
    refine (mul_le_mul g grow (by positivity) (exp_pos _).le).trans_eq ?_
    rw [← mul_assoc,mul_comm _ (t^M),mul_assoc,← exp_add,floorScale]
    congr 2;ring
  have a := scale_pos t
  have b := scale_pos u
  have e : floorScale (t+u) = floorScale t*floorScale u := by
    rw [floorScale,add_div,exp_add];rfl
  rw [loss,loss,e,← mul_div_assoc,div_le_div_iff₀ (by positivity) a]
  linarith only [mul_le_mul_of_nonneg_right m a.le]

lemma loss_mono {x y : ℝ} (hx : beginAt M ≤ x) (le : x ≤ y) : loss M y ≤ loss M x := by
  have e := loss_shift hx (sub_nonneg.mpr le)
  rw [show x+(y-x)=y by ring] at e
  have hy := zero_lt_one.trans_le (((beginAt_one M).trans hx).trans le)
  exact (le_mul_of_one_le_left (loss_pos M hy).le (by linarith only [le])).trans e

def costs (F : ℝ → ℝ) (M : ℕ) (Z h : ℝ) :=
  ∀ t ≥ beginAt M, |F (t+h)-F t| ≤ Z * loss M t

lemma walk {F : ℝ → ℝ} (cap : costs F M Z h) (hz : 0 ≤ Z)
    (hh : 1 ≤ h) (ht : beginAt M ≤ t) (n : ℕ) :
    |F (t+n*h)-F t| + 5*Z*loss M (t+n*h) ≤ 5*Z*loss M t := by
  have h0 := zero_le_one.trans hh
  induction n with
  | zero => simp
  | succ n ih =>
    have a : beginAt M ≤ t+n*h := ht.trans (le_add_of_nonneg_right (by positivity))
    have b := cap _ a
    have d := loss_shift a h0
    have l := loss_pos M (zero_lt_one.trans_le
      ((beginAt_one M).trans (a.trans (le_add_of_nonneg_right h0))))
    have e : 5*loss M (t+n*h+h) ≤ 4*loss M (t+n*h) := by
      linarith only [d,mul_le_mul_of_nonneg_right hh l.le]
    rw [Nat.cast_succ,add_mul,one_mul,← add_assoc]
    linarith only [abs_sub_le (F (t+n*h+h)) (F (t+n*h)) (F t),
      ih,b,mul_le_mul_of_nonneg_left e hz]

#print axioms loss_shift
#print axioms loss_mono
#print axioms walk
end OrbArithmetic.Sharp
