import RayConvo
import RayBase

/-! ## Integrate the parity lower bound across the wider interval -/
noncomputable section
namespace OrbArithmetic.Sharp
open Filter Real Finset MeasureTheory
open OAI.NumberTheory.ExtendedRiemannHypothesis Primes
open scoped Classical Topology
set_option maxHeartbeats 900000
set_option maxRecDepth 6000
set_option linter.concreteInstances false

open NumberField Points

lemma scale_add (x y : ℝ) : floorScale (x+y) = floorScale x*floorScale y := by
  simp only [floorScale,add_div,exp_add]

lemma scale_mono {x y : ℝ} (h : x ≤ y) : floorScale x ≤ floorScale y :=
  exp_le_exp.mpr (by linarith only [h])

lemma scale_shift {a b c : ℝ} (h : a ≤ b+c) :
    1/floorScale b ≤ floorScale c/floorScale a := by
  rw [div_le_div_iff₀ (scale_pos _) (scale_pos _),one_mul,mul_comm,← scale_add]
  exact scale_mono h

variable {K : Type} [Field K] [NumberField K] {A T z h R H : ℝ} {P N : ℕ}

def initial (R A : ℝ) := 24*A*floorScale (R+A)

lemma early (s : Late h T) (al : A ≤ log T)
    (hz : z ∈ Set.Icc (T-R) T) (hp : 1 ≤ P)
    {v : ℝ} (hv : v ∈ Set.Icc (z-A) (z+A)) :
    6*v / floorScale v ≤ 12*floorScale (R+A)*loss P T := by
  have hi : 6*v ≤ 12*T := by linarith only [al,s.wide,s.ht,hz.2,hv.2]
  have sc : T ≤ v+(R+A) := by linarith only [hz.1,hv.1]
  have fs := scale_pos (R+A)
  calc
    _ ≤ 12*T * (1/floorScale v) := by
      rw [← mul_div_assoc,mul_one]
      exact div_le_div_of_nonneg_right hi (scale_pos _).le
    _ ≤ 12*T * (floorScale (R+A)/floorScale T) :=
      mul_le_mul_of_nonneg_left (scale_shift sc) (mul_nonneg (by norm_num) s.st.le)
    _ = 12*floorScale (R+A)*loss 1 T := by rw [loss,pow_one];ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (loss_le hp s.one) (by positivity)

def valid (K : Type) [Field K] [NumberField K] (x : ℝ) :=
  ∀ v ≥ x, log 2 - 6*v / floorScale v ≤ parityScore (pooled K) v

lemma full_lower (s : Late h T) (d : Width h R A N) (al : A ≤ log T)
    (hz : z ∈ Set.Icc (T-R) T) (hp : 1 ≤ P)
    (hH : 0 ≤ H) (top : z+A ≤ H) (ok : valid K (T-R-A)) :
    2*A*massK H - initial R A * loss P T ≤
      ∫ u in (0:ℝ)..H, spread (pooled K) A z u := by
  let B := log 2 - 12*floorScale (R+A)*loss P T
  let F (p : Prime) (x : ℝ) := pooled K p*parity (x-loc p)
  have one (v : ℝ) (hv : v ∈ Set.Icc (z-A) (z+A)) : B ≤ ∑ p ∈ upTo H, F p v := by
    exact (sub_le_sub_left (early s al hz hp hv) _).trans
      ((ok v (by linarith only [hz.1,hv.1])).trans_eq (parity_finite _ (hv.2.trans top)))
  have e := intervalIntegral.integral_mono_on
    (show z-A ≤ z+A by linarith only [d.ap]) (intervalIntegrable_const (c := B))
    (int_sum (S := upTo H) (f := F) (fun p _ => parity_at_int _ p _ _)) one
  rw [full_integral (pooled K) d.ap.le hH top]
  refine le_trans ?_ e
  rw [intervalIntegral.integral_const,smul_eq_mul]
  unfold initial B
  linarith only [mul_le_mul_of_nonneg_left (mass_upper H) d.ap.le]

#print axioms scale_shift
#print axioms full_lower
end OrbArithmetic.Sharp
