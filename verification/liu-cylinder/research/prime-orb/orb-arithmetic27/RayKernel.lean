import RayScale
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! ## Parity in logarithmic coordinates -/
noncomputable section
namespace OrbArithmetic.Sharp
open Filter Real Finset MeasureTheory
open OAI.NumberTheory.ExtendedRiemannHypothesis Primes
open scoped Classical Topology
set_option maxHeartbeats 900000
set_option maxRecDepth 6000
set_option linter.concreteInstances false

/-- Liu's parity kernel without the factor 1/log 2. -/
def parity (u : ℝ) := ((⌊exp u⌋₊%2:ℕ):ℝ) / exp u
def trunc (u : ℝ) := (⌊exp u⌋₊:ℝ) / exp u
def massK (L : ℝ) := ∫ u in (0:ℝ)..L, parity u

lemma trunc_range (u : ℝ) : trunc u ∈ Set.Icc (0:ℝ) 1 :=
  ⟨by unfold trunc; positivity, (div_le_one (exp_pos _)).mpr (Nat.floor_le (exp_pos _).le)⟩

lemma trunc_neg {u : ℝ} (hu : u < 0) : trunc u = 0 := by
  rw [trunc,Nat.floor_eq_zero.mpr (exp_lt_one_iff.mpr hu),Nat.cast_zero,zero_div]

lemma parity_identity (u : ℝ) : parity u = trunc u - trunc (u-log 2) := by
  have e : exp (u-log 2) = exp u/2 := by rw [exp_sub,exp_log (by norm_num)]
  rw [parity,trunc,trunc,e,Nat.floor_div_ofNat]
  have eq : ((⌊exp u⌋₊%2:ℕ):ℝ) + 2*((⌊exp u⌋₊/2:ℕ):ℝ) = (⌊exp u⌋₊:ℝ) :=
    by exact_mod_cast Nat.mod_add_div ⌊exp u⌋₊ 2
  field_simp
  linarith only [eq]

lemma parity_nonneg (u : ℝ) : 0 ≤ parity u := by unfold parity; positivity

lemma parity_neg {u : ℝ} (hu : u < 0) : parity u = 0 := by
  rw [parity,Nat.floor_eq_zero.mpr (exp_lt_one_iff.mpr hu)]
  simp

lemma parity_decay (u : ℝ) : parity u ≤ exp (-u) := by
  have h : ((⌊exp u⌋₊%2:ℕ):ℝ) ≤ 1 := by exact_mod_cast (show ⌊exp u⌋₊%2 ≤ 1 by omega)
  rw [parity,exp_neg,← one_div]
  exact div_le_div_of_nonneg_right h (exp_pos _).le

lemma parity_le (u : ℝ) : parity u ≤ 1 := by
  rw [parity_identity]
  exact (sub_le_self _ (trunc_range _).1).trans (trunc_range _).2

lemma trunc_meas : Measurable trunc :=
  ((measurable_of_countable (fun a : ℕ => (a:ℝ))).comp measurable_exp.nat_floor).div measurable_exp

lemma parity_meas : Measurable parity := by
  rw [funext parity_identity]
  exact trunc_meas.sub (trunc_meas.comp (measurable_id.sub_const _))

lemma bounded_int {f : ℝ → ℝ} (meas : Measurable f) {M : ℝ}
    (le : ∀ u, |f u| ≤ M) (a b : ℝ) : IntervalIntegrable f volume a b :=
  (intervalIntegrable_const (c := M)).mono_fun' meas.aestronglyMeasurable
    (Eventually.of_forall (fun u => by simpa only [Real.norm_eq_abs] using le u))

lemma trunc_int (a b : ℝ) : IntervalIntegrable trunc volume a b :=
  bounded_int trunc_meas (M := 1) (fun u => by rw [abs_of_nonneg (trunc_range _).1]; exact (trunc_range u).2) a b

lemma parity_int (a b : ℝ) : IntervalIntegrable parity volume a b :=
  bounded_int parity_meas (M := 1)
    (fun u => by rw [abs_of_nonneg (parity_nonneg _)];exact parity_le u) a b

#print axioms parity_identity
#print axioms parity_neg
#print axioms parity_decay
#print axioms parity_int
end OrbArithmetic.Sharp
