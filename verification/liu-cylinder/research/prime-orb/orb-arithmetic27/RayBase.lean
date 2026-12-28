import RaySmooth
import RayTests

/-! ## The parity average is a positive reference test -/
noncomputable section
namespace OrbArithmetic.Sharp
open Filter Real Finset MeasureTheory
open OAI.NumberTheory.ExtendedRiemannHypothesis Primes
open scoped Classical Topology
set_option maxHeartbeats 900000
set_option maxRecDepth 6000
set_option linter.concreteInstances false

def blend (N : ℕ) (A L v : ℝ) := smooth (-A) A L v / ((N:ℝ)*massK L)
def gain (N : ℕ) := 1 / (12*(N:ℝ))
def reach (T : ℝ) := 10*log T

structure Width (h R A : ℝ) (N : ℕ) : Prop where
  many : (8:ℝ) ≤ N
  equal : 2*A = N*h
  wide : 2*R+1 < A
  positive : 0 < R

namespace Width
variable {N : ℕ} {h T R A L : ℝ} (d : Width h R A N)
include d

lemma np : 0 < (N:ℝ) := by linarith only [d.many]
lemma ap : 0 < A := by linarith only [d.positive,d.wide]
lemma gp : 0 < gain N := by have := d.np;unfold gain;positivity

lemma weight (hL : log 2 ≤ L) : 2 ≤ N*massK L ∧ N*massK L ≤ N := by
  constructor
  · exact (show (2:ℝ) = 8*(1/4) by norm_num).le.trans
      (mul_le_mul d.many (mass_lower hL) (by norm_num) d.np.le)
  exact mul_le_of_le_one_right d.np.le ((mass_upper _).trans log_two.2)

lemma base (s : Late h T) (al : A ≤ log T) :
    BaseTest h T R (gain N) (blend N A (reach T)) := by
  have hL : log 2 ≤ reach T := by unfold reach;linarith only [log_two.2,s.log1]
  have l0 : 0 ≤ reach T := by linarith only [log_two.1,hL]
  obtain ⟨low,hi⟩ := d.weight hL
  have pos : 0 < N*massK (reach T) := by linarith only [low]
  have hn := d.np
  refine ⟨d.gp,?_,?_,?_,?_,?_,?_⟩
  · rw [gain,div_le_iff₀ (by positivity)]
    linarith only [d.many]
  · exact fun v => div_nonneg (smooth_nonneg l0 ..) pos.le
  · intro v hv
    have u := smooth_inner hL (a := -A) (b := A) (v := v)
      (by linarith only [hv.1,d.ap]) (by linarith only [d.wide,log_two.2,hv.2])
    rw [blend,le_div_iff₀ pos]
    refine (mul_le_mul_of_nonneg_left hi (mul_nonneg (by norm_num) d.gp.le)).trans ?_
    exact le_trans (by rw [gain];field_simp;norm_num : 3*gain N*N ≤ 1/4) u
  · intro v S
    unfold blend
    rw [← sum_div,div_le_one pos]
    exact smooth_period l0 s.sh (by linarith only [d.equal]) v S
  · intro v ne
    by_contra b
    apply ne
    unfold blend
    rw [smooth_zero l0,zero_div]
    rw [radius,not_le,lt_abs] at b
    unfold reach
    rcases b with e|e
    · right;linarith only [al,e,s.log0]
    · left;linarith only [al,e,s.log0]
  intro v y
  unfold blend
  rw [← sub_le_iff_le_add',← sub_div,div_le_iff₀ pos]
  have cost := mul_le_mul_of_nonneg_left low (div_nonneg (abs_nonneg (v-y)) (by norm_num : (0:ℝ) ≤ 2))
  linarith only [cost,smooth_drift l0 (-A) A v y]
end Width

lemma choose_width {h R : ℝ} (hh : 0 < h) (hr : 0 < R) :
    ∃ (N : ℕ) (A : ℝ), Width h R A N := by
  obtain ⟨N,hn⟩ := exists_nat_gt (max (8:ℝ) (2*(2*R+1)/h))
  refine ⟨N,N*h/2,(le_max_left ..).trans hn.le,by ring,?_,hr⟩
  linarith only [(div_lt_iff₀ hh).mp ((le_max_right ..).trans_lt hn)]

#print axioms choose_width
#print axioms Width.base
#print axioms Width.weight
end OrbArithmetic.Sharp
