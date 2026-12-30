import WidthCofinal

/-! ## Actual excess at one position can exceed every fixed amount -/
noncomputable section
namespace OrbArithmetic.Peak
open Filter Real Finset NumberField
open OAI.NumberTheory.ExtendedRiemannHypothesis Primes
open OrbArithmetic.Points OrbArithmetic.Sharp OrbArithmetic.Varying
open scoped Classical Topology
set_option maxHeartbeats 1000000
set_option maxRecDepth 6000
set_option linter.concreteInstances false

variable {K : Type} [Field K] [NumberField K] {q : ℕ} {sa : ScaleParams} {s : Scale q sa}

open OrbArithmetic.Sampling

/-- A fixed power relation absorbs any finite list of logarithmic powers. -/
theorem eventually_room (q : ℕ) (sa : ScaleParams) (D : ℕ) :
    ∀ᶠ s in Scale.large q sa, (log s.m)^D ≤ (s.b:ℝ) := by
  have ev := ((isLittleO_pow_log_id_atTop (n := D)).const_mul_left ((sa.J:ℝ)^D)).bound one_pos
  filter_upwards [Scale.tendsto_b_real.eventually ev] with s hs
  rw [s.m_eq,Nat.cast_pow,log_pow,mul_pow]
  simpa [Real.norm_eq_abs] using (le_abs_self _).trans hs

theorem eventually_good (K : Type) [Field K] [NumberField K] [IsGalois ℚ K]
    (q : ℕ) (sa : ScaleParams) : ∀ᶠ s in Scale.large q sa, Good K s := by
  obtain ⟨B,D,cap⟩ := uniform K q
  filter_upwards [Scale.tendsto_b.eventually (eventually_ge_atTop B),
    eventually_room q sa D] with s hb hd
  exact cap s hb hd

/-- Retains the complete existential data of a large point reading.
The core uses the differential weight and the inverse direction in the band test. -/
def High (K : Type) [Field K] [NumberField K] (s : Scale q sa) (L : ℝ) : Prop :=
  Testable s ∧ Good K s ∧ ∀ u, Phase s u → u ∈ s.H.carrier ∧
    ∀ g : Gal(K/ℚ), log q / Module.finrank ℚ K + s.b / (s.m:ℝ) + L <
      s.core.weight (u/s.X) (primeWeight g⁻¹)

theorem peaks (K : Type) [Field K] [NumberField K] [IsGalois ℚ K]
    (hp : q.Prime) (hq : 1 ≤ log q) {J : ℕ} (hj : 100000 ≤ J) (L : ℝ) :
    ∃ᶠ s in Scale.large q (params q J hq hj), High K s L := by
  let d := (Module.finrank ℚ K:ℝ)
  have hd : 0 < d := by unfold d; exact_mod_cast (show 0 < Module.finrank ℚ K from Module.finrank_pos)
  let C := (log q + (3+L)*d)/2
  have ev : ∀ᶠ s in Scale.large q (params q J hq hj), C < log s.b :=
    (tendsto_log_atTop.comp Scale.tendsto_b_real).eventually (eventually_gt_atTop _)
  refine ((cofinal hp hq hj).and_eventually ((eventually_good K q _).and ev)).mono ?_
  rintro s ⟨h,good,large⟩
  refine ⟨h,good,fun u hu => ⟨by rw [h.1];exact phase_inside s hu,fun g => ?_⟩⟩
  have b : (s.b:ℝ) / s.m ≤ 1 :=
    (div_le_one (by exact_mod_cast s.m_pos : 0 < (s.m:ℝ))).mpr (by exact_mod_cast s.b_le_m)
  have ref : log q / d + (3+L) < 2 * log s.b / d := by
    unfold C at large
    field_simp
    linarith only [large]
  exact lt_of_lt_of_le (by
    change log q / d + _ + L < 2 * log s.b / d - 2 * toll s
    linarith only [ref,b,toll_one s]) (good.value h.2.2 hu g⁻¹).1

#print axioms eventually_room
#print axioms eventually_good
#print axioms peaks
end OrbArithmetic.Peak
