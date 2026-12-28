import ArcRange

/-! ## Replace the differential weight by the usual log p / p -/
noncomputable section
namespace OrbArithmetic.Points
open Filter Real NumberField FieldTarget
open OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis
open Primes Activation Activation.High Activation.Extraction Activation.LowSensors
open OrbArithmetic.Windows
open scoped Topology Classical
set_option linter.concreteInstances false
set_option maxRecDepth 6000
set_option maxHeartbeats 950000
open MeasureTheory
variable {q : ℕ} {P : ScaleParams} {K : Type} [Field K] [NumberField K]

def ordinary (g : Gal(K/ℚ)) (p : Nat.Primes) := mass g p * (log p.val / p.val)

lemma ordinary_le (g : Gal(K/ℚ)) (p : Nat.Primes) :
    ordinary g p ≤ log p.val / p.val :=
  mul_le_of_le_one_left (div_nonneg
    (log_nonneg (by exact_mod_cast p.property.one_lt.le)) (Nat.cast_nonneg _))
    (mass_le_one g p)

lemma ordinary_eq (g : Gal(K/ℚ)) (p : Nat.Primes) :
    ordinary g p - primeWeight g p = ordinary g p * (1/p.val) := by
  have hp : (p.val:ℝ) ≠ 0 := by exact_mod_cast p.property.ne_zero
  unfold ordinary primeWeight dLog
  field_simp
  ring

lemma ordinary_ge (g : Gal(K/ℚ)) (p : Nat.Primes) :
    primeWeight g p ≤ ordinary g p := by
  rw [← sub_nonneg,ordinary_eq]
  exact mul_nonneg (mul_nonneg (mass_nonneg ..) (div_nonneg
    (log_nonneg (by exact_mod_cast p.property.one_lt.le)) (Nat.cast_nonneg _))) (by positivity)

lemma from_X {s : Scale q P} {x : ℝ} (hx : 0 < x) (hi : x ≤ s.b/s.X) :
    1 ≤ s.b/x ∧ 2*log (s.b/x)*(s.b*x) ≤ 1/s.m := by
  let u := (s.b:ℝ) / x
  have hb : (2:ℝ) ≤ s.b := by exact_mod_cast s.b_ge
  have hb1 : 1 ≤ (s.b:ℝ) := by linarith
  have hm : 1 ≤ (s.m:ℝ) := by exact_mod_cast s.m_pos
  have hm0 := zero_lt_one.trans_le hm
  have hb0 := zero_lt_one.trans_le hb1
  have hu : s.X ≤ u := (le_div_iff₀ hx).mpr (by
    rw [mul_comm]; exact (le_div_iff₀ s.X_pos).mp hi)
  have h1 : 1 ≤ u := le_trans (one_le_mul_of_one_le_of_one_le
    (one_le_pow₀ hm) (one_le_pow₀ hb1)) hu
  refine ⟨h1,?_⟩
  have hu0 := zero_lt_one.trans_le h1
  have h4 : 4 * s.m * (s.b:ℝ)^2 ≤ √u := by
    rw [le_sqrt (by positivity) hu0.le]
    have h16 : 16 ≤ (s.b:ℝ)^4 := by
      exact le_trans (by norm_num : (16:ℝ) ≤ 2^4) (by gcongr)
    calc
      _ = 16 * (s.m:ℝ)^2 * (s.b:ℝ)^4 := by ring
      _ ≤ (s.b:ℝ)^4 * (s.m:ℝ)^2 * (s.b:ℝ)^4 := by gcongr
      _ = (s.m:ℝ)^2 * (s.b:ℝ)^8 := by ring
      _ ≤ s.X := by rw [s.X_eq]; gcongr; norm_num
      _ ≤ _ := hu
  have hlog : log u ≤ 2*√u := by
    have hl := log_le_self (sqrt_nonneg u)
    rw [log_sqrt hu0.le] at hl
    linarith
  have de : (s.b:ℝ)*x = (s.b:ℝ)^2/u := by unfold u; field_simp
  rw [de,← mul_div_assoc,div_le_div_iff₀ hu0 hm0,one_mul]
  calc
    _ ≤ 2 * (2*√u) * (s.b:ℝ)^2 * s.m := by gcongr
    _ = √u * (4 * s.m * (s.b:ℝ)^2) := by ring
    _ ≤ √u * √u := mul_le_mul_of_nonneg_left h4 (sqrt_nonneg _)
    _ = u := mul_self_sqrt hu0.le

theorem correction {s : Scale q P} {x : ℝ} (hx : 0 < x) (hi : x ≤ s.b/s.X)
    (g : Gal(K/ℚ)) :
    s.L.weight x (ordinary g) - s.L.weight x (primeWeight g) ≤ 1/(s.m:ℝ) := by
  obtain ⟨hu,small⟩ := from_X (s := s) hx hi
  have h := prime_budget hu (s.L.primes x)
    (fun p hp => (actual_range (s := s) hx p hp).2)
  unfold Band.weight
  rw [← Finset.sum_sub_distrib]
  apply le_trans _ ((mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ (s.b:ℝ)*x)).trans small)
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun p hp => ?_
  rw [ordinary_eq]
  exact mul_le_mul (ordinary_le _ _) (actual_range (s := s) hx p hp).1
    (by positivity) (div_nonneg (log_nonneg (by exact_mod_cast p.property.one_lt.le))
      (Nat.cast_nonneg _))

#print axioms correction
end OrbArithmetic.Points
