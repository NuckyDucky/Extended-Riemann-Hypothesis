import XiWindow
import CylinderPair

noncomputable section
namespace XiTent
open FieldTarget FieldTarget.NewtonReview NumberField MeasureTheory Set XiIdeal
open FieldTarget.CylinderThesis.TurnPulse DedekindZetaZeroFree.Odlyzko
open Real
variable (K : Type) [Field K] [NumberField K]

def c : ℝ := Real.log 2 / 2
def L (s : ℂ) : ℂ := (1-Complex.exp (-s * (Real.log 2 : ℝ)))*
    (1-Complex.exp ((s-1)*(Real.log 2 : ℝ)))/(s*(1-s))
def Z (u : ℝ) : ℝ := c * exp u - ∑' p : Newton.Powers K,
  Real.log (primeIdealNorm K p.1) * tent (1/2) (exp (u-Newton.rate K p))

theorem below {u : ℝ} (hu : u ≤ log 2) : prime K u = 0 := by
  unfold prime
  suffices h : (fun p => ramp K p u) = fun _ => 0 by rw [h, tsum_zero]
  funext p
  have hn : 2 ≤ primeIdealNorm K p.1 := one_lt_primeIdealNorm K p.1
  have h : log 2 ≤ log (primeIdealNorm K p.1) :=
    log_le_log (by norm_num) (by exact_mod_cast hn)
  have hr : u ≤ Newton.rate K p := by
    unfold Newton.rate
    exact (hu.trans h).trans (le_mul_of_one_le_left
      (le_trans (log_nonneg (by norm_num)) h) (by simp))
  unfold ramp
  rw [max_eq_right (sub_nonpos.mpr (exp_le_one_iff.mpr (sub_nonpos.mpr hr))), mul_zero]

theorem form (u : ℝ) : Z K u = c * exp u -
    (prime K (u-log 2) - 3/2 * prime K u + 1/2 * prime K (u+log 2)) := by
  unfold Z
  congr 1
  apply HasSum.tsum_eq
  refine (((ramp_sum K (u-log 2)).hasSum.sub ((ramp_sum K u).hasSum.mul_left (3/2))).add
    ((ramp_sum K (u+log 2)).hasSum.mul_left (1/2))).congr_fun ?_
  intro p
  simp only [ramp, Pair.tent_of_depth (by norm_num : (0:ℝ)<1/2)
    (by norm_num : (1:ℝ)/2 ≤ 1)]
  rw [show u-log 2-Newton.rate K p = u-Newton.rate K p-log 2 by ring,
    show u+log 2-Newton.rate K p = u-Newton.rate K p+log 2 by ring,
    exp_sub (u-Newton.rate K p), exp_add, exp_log (by norm_num : (0:ℝ)<2)]
  generalize exp (u-Newton.rate K p) = x
  rw [show x/2 = 1/2*x by ring, show x*2-1 = 2*(x-1/2) by ring,
    show max (2*(x-1/2)) 0 = 2*max (x-1/2) 0 by rw [mul_max_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 2), mul_zero]]
  simp only [max_comm _ (0:ℝ)]
  ring

theorem shifts (u : ℝ) : Z K u = -Xi.discrepancy K (u-log 2) +
    3/2*Xi.discrepancy K u - 1/2*Xi.discrepancy K (u+log 2) := by
  rw [form]
  simp only [Xi.discrepancy, XiTail.adjust, c, exp_sub, exp_add, exp_log (by norm_num : (0:ℝ)<2)]
  ring

def F (s : ℂ) (a u : ℝ) := (prime K (u+a) : ℂ) * Complex.exp (-(s*u))

theorem Fzero (s : ℂ) {a : ℝ} (ha : a ≤ log 2) :
    (Ioi (0:ℝ)).indicator (F K s a) = F K s a := by
  funext u
  by_cases hu : 0 < u
  · exact indicator_of_mem hu _
  rw [indicator_of_notMem (show u ∉ Ioi (0:ℝ) from hu)]
  simp [F, below K (show u+a ≤ log 2 by linarith)]


set_option maxHeartbeats 1200000
theorem Fshift {s : ℂ} (hs : 3 < s.re) {a : ℝ} (ha : a ≤ log 2) :
    IntegrableOn (F K s a) (Ioi 0) ∧
    (∫ u in Ioi 0, F K s a u) =
      Complex.exp (s*a) * (-logDeriv (dedekindZeta K) s / (s*(s-1))) := by
  have h0 : (0:ℝ) ≤ log 2 := log_nonneg (by norm_num)
  have hi : Integrable (F K s 0) := by
    rw [← Fzero K s h0, integrable_indicator_iff measurableSet_Ioi]
    unfold F
    simp only [add_zero]
    exact prime_integrable K hs
  have he : F K s a = fun u => Complex.exp (s*a) * F K s 0 (u+a) := by
    funext u
    simp only [F, add_zero, Complex.ofReal_add]
    rw [mul_left_comm, ← Complex.exp_add]
    ring_nf
  rw [← integrable_indicator_iff measurableSet_Ioi, ← integral_indicator measurableSet_Ioi,
    Fzero K s ha, he]
  refine ⟨(hi.comp_add_right a).const_mul _, ?_⟩
  rw [integral_const_mul, integral_add_right_eq_self, ← Fzero K s h0,
    integral_indicator measurableSet_Ioi]
  simp only [F,add_zero,prime_integral K hs]

theorem transform {s : ℂ} (hs : 3 < s.re) :
    (∫ u : ℝ in Ioi 0, (Z K u : ℂ)*Complex.exp (-(s*u))) =
      L s * logDeriv (dedekindZeta K) s + (c:ℂ)/(s-1) := by
  have h0 : (0:ℝ) ≤ log 2 := log_nonneg (by norm_num)
  have ha : (1-s).re < 0 := by simp; linarith
  obtain ⟨hm,em⟩ := Fshift K hs (show -log 2 ≤ log 2 by linarith)
  obtain ⟨hz,ez⟩ := Fshift K hs h0
  obtain ⟨hp,ep⟩ := Fshift K hs (le_refl (log 2))
  have eq : (fun u : ℝ => (Z K u : ℂ)*Complex.exp (-(s*u))) = fun u : ℝ =>
      (c:ℂ)*Complex.exp ((1-s)*u) - (F K s (-log 2) u -
        (3/2:ℂ)*F K s 0 u + (1/2:ℂ)*F K s (log 2) u) := by
    funext u
    rw [form, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_exp, sub_mul,
      mul_assoc, ← Complex.exp_add, show (u:ℂ) + -(s*u) = (1-s)*u by ring]
    simp only [F, add_zero, sub_eq_add_neg]
    push_cast
    ring
  have hh : IntegrableOn (fun u => F K s (-log 2) u - (3/2:ℂ)*F K s 0 u + (1/2:ℂ)*F K s (log 2) u) (Ioi 0) :=
    (hm.sub (hz.const_mul (3/2:ℂ))).add (hp.const_mul (1/2:ℂ))
  rw [eq, integral_sub ((integrableOn_exp_mul_complex_Ioi ha 0).const_mul _)
    hh, integral_const_mul,
    integral_exp_mul_complex_Ioi ha, integral_add (hm.sub' (hz.const_mul (3/2:ℂ))) (hp.const_mul (1/2:ℂ)),
    integral_sub hm (hz.const_mul (3/2:ℂ)), integral_const_mul, integral_const_mul, em, ez, ep]
  have ho : s ≠ 1 := by rintro rfl; norm_num at hs
  have hn : s ≠ 0 := by rintro rfl; norm_num at hs
  unfold L
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, Complex.ofReal_neg, mul_neg,
    neg_mul, one_mul, sub_mul, Complex.exp_sub, Complex.exp_neg,
    ← Complex.ofReal_exp, exp_log (by norm_num : (0:ℝ)<2)]
  push_cast
  field_simp [Complex.exp_ne_zero, sub_ne_zero.mpr ho, sub_ne_zero.mpr ho.symm]
  ring

open FieldTarget.NewtonReview.SquareTest.PrimeExpansion

theorem finiteCut {u T : ℝ} (hu : u+log 2 ≤ T) :
    Z K u = c * exp u - ∑ p ∈ throughRate K T,
      Real.log (primeIdealNorm K p.1) * tent (1/2) (exp (u-Newton.rate K p)) := by
  unfold Z
  congr 1
  apply tsum_eq_sum
  intro p hp
  rw [mem_throughRate] at hp
  have h : exp (u-Newton.rate K p) ≤ 1/2 := by
    rw [show (1:ℝ)/2 = exp (-log 2) by rw [exp_neg,exp_log (by norm_num : (0:ℝ)<2),one_div]]
    exact exp_le_exp.mpr (by linarith)
  unfold tent
  rw [max_eq_left ((min_le_left _ _).trans (sub_nonpos.mpr h)), mul_zero]

theorem finiteZ (u : ℝ) :
    Z K u = c * exp u - ∑ p ∈ throughRate K (u+log 2),
      Real.log (primeIdealNorm K p.1) * tent (1/2) (exp (u-Newton.rate K p)) :=
  finiteCut K le_rfl

theorem summable_tent (u : ℝ) : Summable (fun p : Newton.Powers K =>
    Real.log (primeIdealNorm K p.1) * tent (1/2) (exp (u-Newton.rate K p))) := by
  apply summable_of_ne_finset_zero (s := throughRate K (u+log 2))
  intro p hp
  rw [mem_throughRate] at hp
  have h : exp (u-Newton.rate K p) ≤ 1/2 := by
    rw [show (1:ℝ)/2 = exp (-log 2) by rw [exp_neg,exp_log (by norm_num : (0:ℝ)<2),one_div]]
    exact exp_le_exp.mpr (by linarith)
  unfold tent
  rw [max_eq_left ((min_le_left _ _).trans (sub_nonpos.mpr h)), mul_zero]

open Filter Topology
theorem continuous_Z : Continuous (Z K) := by
  rw [continuous_iff_continuousAt]
  intro x
  let T := x+1+log 2
  let f := fun u : ℝ => c * exp u - ∑ p ∈ throughRate K T,
      Real.log (primeIdealNorm K p.1) * tent (1/2) (exp (u-Newton.rate K p))
  have hf : Continuous f := by unfold f tent; fun_prop
  apply hf.continuousAt.congr
  filter_upwards [gt_mem_nhds (show x < x+1 by linarith)] with u hu
  exact (finiteCut K (show u+log 2 ≤ T by unfold T; linarith)).symm

theorem growth : ∃ C : ℝ, 0 ≤ C ∧ ∀ u : ℝ, 0 ≤ u → |Z K u| ≤ C * exp (2*u) := by
  obtain ⟨C,hC,hb⟩ := prime_bound K
  have hc : 0 ≤ c := div_nonneg (log_nonneg (by norm_num)) (by norm_num)
  refine ⟨c + 4*C, by positivity, fun u hu => ?_⟩
  have hm := (hb (u-log 2)).trans (mul_le_mul_of_nonneg_left
    (exp_le_exp.mpr (show 2*(u-log 2) ≤ 2*u by linarith [log_nonneg (by norm_num : (1:ℝ) ≤ 2)])) hC)
  have hp := hb (u+log 2)
  rw [mul_add, exp_add, two_mul (log 2), exp_add, exp_log (by norm_num : (0:ℝ)<2)] at hp
  have he := mul_le_mul_of_nonneg_left
    (exp_le_exp.mpr (show u ≤ 2*u by linarith)) hc
  rw [form, abs_le]
  constructor <;> linarith [prime_nonneg K (u-log 2), prime_nonneg K u,
    prime_nonneg K (u+log 2), hb u, mul_nonneg hc (exp_pos u).le]

#print axioms growth
#print axioms continuous_Z
#print axioms summable_tent
#print axioms finiteZ
#print axioms shifts
#print axioms transform
end XiTent
