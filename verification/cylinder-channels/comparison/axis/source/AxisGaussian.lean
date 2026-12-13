import AxisGaussianExp
import AxisGaussianPoly
import OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Gaussian.Kernel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-!
# Polynomial approximation on the full translation interval

A Taylor polynomial for the density on [-4T,4T] suffices for every
interval of width at most T and every center of absolute value at most
2T, even after translating by u in [-T,T]. Integrating it exactly
leaves a polynomial in u. The Gaussian weight and its integral identity
are from OpenAI math, Primes/Gaussian/Kernel, revision
0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.
-/

namespace FieldTarget.AxisGaussian
open Filter Real Finset MeasureTheory
open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Gaussian

private noncomputable def coeff (v : ℝ) (i : ℕ) : ℝ :=
  (-1 / (2*v)) ^ i / i.factorial / √(2*π*v)

private theorem density_bound {c T : ℝ} (hc : 0 < c) (hT : 0 < T) (hv : 1 ≤ c*T)
    {N : ℕ} (hN : (exp 1 * (8/c) + 7) * T ≤ N) {y : ℝ} (hy : |y| ≤ 4*T) :
    |density (c*T) y - ∑ i ∈ range N, coeff (c*T) i * y^(2*i)| ≤ exp (-7*T) := by
  let z := -y^2 / (2*(c*T))
  have hz : |z| ≤ (8/c)*T := by
    have hs : y^2 ≤ (4*T)^2 := by
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hy 2
    unfold z
    rw [abs_div, abs_neg, abs_of_nonneg (sq_nonneg _), abs_of_pos (by positivity)]
    rw [div_le_iff₀ (by positivity)]
    convert hs using 1
    field_simp
    ring
  have he : exp 1 * |z| - N ≤ -7*T := by
    linarith only [hN,mul_le_mul_of_nonneg_left hz (exp_pos 1).le]
  have hs : 1 ≤ √(2*π*(c*T)) := by
    rw [one_le_sqrt]
    exact one_le_mul_of_one_le_of_one_le (by linarith only [two_le_pi]) hv
  have eq : (∑ i ∈ range N, coeff (c*T) i * y^(2*i)) =
      (∑ i ∈ range N, z^i / i.factorial) / √(2*π*(c*T)) := by
    rw [Finset.sum_div]
    refine sum_congr rfl fun i _ => ?_
    have h : z = -1 / (2*(c*T)) * y^2 := by unfold z; ring
    rw [h,mul_pow,pow_mul,coeff]
    ring
  rw [density,eq,← sub_div,abs_div,abs_of_pos (zero_lt_one.trans_le hs)]
  exact (div_le_self (abs_nonneg _) hs).trans ((tail z N).trans (exp_le_exp.mpr he))

private theorem approximate {c T : ℝ} (hc : 0 < c) (hT : 0 < T) (hv : 1 ≤ c*T)
    {N : ℕ} (hN : (exp 1 * (8/c) + 7) * T ≤ N)
    (B : ℝ) (hb : 0 ≤ B) (hbT : B ≤ T) (x : ℝ) (hx : |x| ≤ 2*T) :
    ∃ p : Polynomial ℝ, p.natDegree ≤ 2*N ∧ ∀ u : ℝ, |u| ≤ T →
      |weight B (c*T) (x+u) - p.eval u| ≤ exp (-6*T) := by
  let f (y : ℝ) := ∑ i ∈ range N, coeff (c*T) i * y^(2*i)
  have hf : Continuous f := by unfold f; fun_prop
  obtain ⟨p,hp,h⟩ := integrate (coeff (c*T)) x B N
  refine ⟨p,hp,fun u hu => ?_⟩
  have hle : x+u-B ≤ x+u := sub_le_self _ hb
  have err : ‖∫ y in x+u-B..x+u, density (c*T) y - f y‖ ≤
      exp (-7*T) * |x+u - (x+u-B)| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro y hy
    rw [Set.uIoc_of_le hle] at hy
    rw [Real.norm_eq_abs]
    apply density_bound hc hT hv hN
    obtain ⟨hl,hr⟩ := abs_le.mp hx
    obtain ⟨hl',hr'⟩ := abs_le.mp hu
    rw [abs_le]
    constructor <;> linarith only [hl,hr,hl',hr',hy.1,hy.2,hbT,hT]
  rw [intervalIntegral.integral_sub ((continuous_density _).intervalIntegrable _ _)
    (hf.intervalIntegrable _ _), Real.norm_eq_abs, sub_sub_cancel, abs_of_nonneg hb] at err
  rw [weight_eq, h]
  apply err.trans
  calc
    _ ≤ exp (-7*T) * exp T :=
      mul_le_mul_of_nonneg_left (by linarith only [hbT,add_one_le_exp T]) (exp_pos _).le
    _ = exp (-6*T) := by rw [← exp_add]; congr 1; ring

theorem approx (c : ℝ) (hc : 0 < c) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℝ in atTop, ∀ B : ℝ, 0 ≤ B → B ≤ T →
      ∀ x : ℝ, |x| ≤ 2*T → ∃ p : Polynomial ℝ, (p.natDegree : ℝ) ≤ C*T ∧
        ∀ u : ℝ, |u| ≤ T → |weight B (c*T) (x+u) - p.eval u| ≤ exp (-6*T) := by
  let A := exp 1 * (8/c) + 7
  have ha : 0 < A := by unfold A; positivity
  refine ⟨2 * (A + 1), by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (1:ℝ), eventually_ge_atTop (1/c)] with T ht hv
  have hT := zero_lt_one.trans_le ht
  have hv' := (div_le_iff₀' hc).mp hv
  intro B hB hb x hx
  obtain ⟨p,hp,he⟩ := approximate hc hT hv' (Nat.le_ceil (A*T)) B hB hb x hx
  refine ⟨p,?_,he⟩
  have hcast : (p.natDegree:ℝ) ≤ 2 * (⌈A*T⌉₊:ℝ) := by exact_mod_cast hp
  linarith only [hcast, Nat.ceil_lt_add_one (mul_pos ha hT).le,ht]

end FieldTarget.AxisGaussian

#print axioms FieldTarget.AxisGaussian.approx
