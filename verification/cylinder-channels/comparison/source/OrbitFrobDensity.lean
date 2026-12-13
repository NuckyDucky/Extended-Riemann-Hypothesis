import Batteries.Tactic.OpenPrivate
import OAI.NumberTheory.Transcendence.Arith.Prime.Tauberian
import OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.FrobAPI

/-!
# First moments from the Frobenius place mass

The coefficient below is read directly from primeWeight and dLog.
Its bounds use the place mass and its boundary uses the residue data.
There is no division by a logarithm.

Inputs from OpenAI math, revision 0a7d702ba75db81ba09de7600adeefcd637588c1
(Apache-2.0). The pole subtraction and cutoff normalization adapt
Primes/ChebotarevProof.lean. The independent analytic input here is
Weight.theta_tendsto in Transcendence/Arith/Prime/Tauberian.lean.
License in ../../external-comparison/original/lean/LICENSE.
-/

namespace FieldTarget.OrbitFrob

open Filter Real NumberField
open scoped Topology
open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
open OAI.NumberTheory.Transcendence.Arith.Prime.PIT
open private Tauberian.Weight Tauberian.Weight.mk Tauberian.theta Tauberian.Weight.theta_tendsto from
  OAI.NumberTheory.Transcendence.Arith.Prime.Tauberian

variable {K : Type} [Field K] [NumberField K]
variable {g : Gal(K/ℚ)} {d : ℕ} {r : ℂ → ℂ}

noncomputable def coefficient (g : Gal(K/ℚ)) (d : ℕ) (p : Nat.Primes) : ℝ :=
  (d : ℝ) * mass g p * (((p.val : ℝ) - 1) / p.val)

theorem bounds (g : Gal(K/ℚ)) (d : ℕ) (p : Nat.Primes) :
    coefficient g d p ∈ Set.Icc (0 : ℝ) d := by
  have hp : 1 < (p.val : ℝ) := by exact_mod_cast p.prop.one_lt
  have hpos := zero_lt_one.trans hp
  have hfrac : ((p.val : ℝ) - 1) / p.val ≤ 1 :=
    (div_le_iff₀ hpos).mpr (by linarith)
  have hn : 0 ≤ (d : ℝ) * mass g p := mul_nonneg (by positivity) (mass_nonneg _ _)
  unfold coefficient
  exact ⟨mul_nonneg hn (div_nonneg (sub_nonneg.mpr hp.le) hpos.le),
    (mul_le_of_le_one_right hn hfrac).trans
      (mul_le_of_le_one_right (by positivity) (mass_le_one _ _))⟩

theorem coefficient_log (g : Gal(K/ℚ)) (d : ℕ) (p : Nat.Primes) :
    coefficient g d p * log p.val = (p.val : ℝ) * (d * primeWeight g p) := by
  have hp : (0 : ℝ) < p.val := Nat.cast_pos.mpr p.prop.pos
  unfold coefficient primeWeight dLog
  field_simp

theorem boundary (hd : 0 < d) (hw : PrimeAnalytic (primeWeight g) r d) :
    Boundary (coefficient g d) := by
  obtain ⟨F, hF, hsum⟩ := hw.hasResidues
  have r1 : r 1 = 1 / d := (hw.boundary 1 rfl).trans (ite_eq_left rfl)
  refine ⟨fun z => d * (F z - r 1 / (z - 1)), fun z hz => ?_, fun z hz => ?_⟩
  · change 1 ≤ z.re at hz
    have h := (hF z ((by norm_num : (1 : ℝ) / 2 < 1).trans_le hz)).continuousAt
    apply ContinuousAt.continuousWithinAt
    apply ContinuousAt.const_mul
    by_cases e : z = 1
    · subst z; exact h
    have rz : r z = 0 := by
      rcases hz.eq_or_lt with hz | hz
      · exact (hw.boundary z hz.symm).trans (ite_eq_right e)
      exact (hsum z hz).1
    simp only [rz, zero_div, sub_zero] at h
    exact h.sub (continuousAt_const.div (continuousAt_id.sub continuousAt_const)
      (sub_ne_zero.mpr e))
  · have hdz : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
    dsimp only
    rw [mul_sub, ← mul_div_assoc, r1, mul_one_div_cancel hdz, sub_add_cancel]
    apply ((hsum z hz).2.mul_left (d : ℂ)).congr_fun
    intro p
    have hp : (0 : ℝ) < p.val := Nat.cast_pos.mpr p.prop.pos
    rw [coefficient_log, sub_eq_add_neg, add_mul, one_mul, Complex.exp_add, ← Complex.ofReal_exp,
      exp_log hp, Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_natCast d]
    ring

noncomputable def segment (s z : ℝ) : Finset Nat.Primes := primes ⌊z / s⌋₊

theorem mem_segment {s z : ℝ} {p : Nat.Primes} (hs : 0 < s) :
    p ∈ segment s z ↔ s * p.val ≤ z := by
  rw [segment, mem_primes, Nat.le_floor_iff' p.prop.ne_zero, le_div_iff₀' hs]

theorem first_moment (hd : 0 < d) (hw : PrimeAnalytic (primeWeight g) r d)
    {a : ℝ} (ha : 0 < a) :
    Tendsto (fun s => ∑ p ∈ segment s a, s * p.val * (d * primeWeight g p))
      (𝓝[>] 0) (𝓝 a) := by
  have hmass : Tauberian.Weight (coefficient g d) d :=
    Tauberian.Weight.mk (fun p => (bounds g d p).1) (fun p => (bounds g d p).2) (by positivity)
  have ht : Tendsto (fun s => a / s) (𝓝[>] 0) atTop :=
    tendsto_inv_nhdsGT_zero.const_mul_atTop ha
  have h := ((Tauberian.Weight.theta_tendsto hmass (boundary hd hw)).comp ht).const_mul a
  rw [mul_one] at h
  apply h.congr'
  filter_upwards with s
  simp only [Function.comp_apply, div_div_eq_mul_div, Tauberian.theta, segment,
    coefficient_log, mul_assoc, ← Finset.mul_sum]
  field_simp
  congr 1
  exact Finset.sum_congr rfl fun p _ => by ring

end FieldTarget.OrbitFrob

#print axioms FieldTarget.OrbitFrob.bounds
#print axioms FieldTarget.OrbitFrob.coefficient_log
#print axioms FieldTarget.OrbitFrob.boundary
#print axioms FieldTarget.OrbitFrob.mem_segment
#print axioms FieldTarget.OrbitFrob.first_moment
