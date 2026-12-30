import OrbCore

/-!
## Recovering the core lower bound by feeding a recurring interval to the receiver

We use the local AxisGrowth.gather, AxisControl accounting and the
AxisCofinal revisit argument from RootedComparison. Only the identity
asymptotic over K and the total over the rationals enter. The price
contradiction is through the actual 35-coordinate sketch.
-/
namespace OrbArithmetic
open Filter Topology Real NumberField
open OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis
open Primes Activation Activation.High Activation.Extraction DigitSum
open FieldTarget FieldTarget.WordTrial FieldTarget.AxisGrowth
open scoped Classical
set_option linter.concreteInstances false

variable {K A : Type} [Field K] [NumberField K] [Field A] [IsAlgClosed A]
  {Q : DigitPrime K} {sa : ScaleParams} {H : ColdPrice A} {i : K →+* A}
  {J : ColdPrice (ZMod Q.q)}


variable [IsGalois ℚ K]

omit [IsGalois ℚ K] in
/-- A block on each large enough regular scale gives the upper limit on
every fixed core. Recurrence is tested on a thickening of that core. -/
theorem core_upper (Q : DigitPrime K)
    (blocked : ∀ P : ScaleParams, ∃ C : ℕ,
      ∀ᶠ s in Scale.large Q.q P, ∀ g : Gal(K/ℚ), ¬ Supply (Q := Q) s g C 0 1)
    (s : Scale Q.q sa) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x in 𝓝[>] (0:ℝ), ∀ g : Gal(K/ℚ),
      s.core.weight x (primeWeight g) < log Q.q / Module.finrank ℚ K + ε := by
  obtain ⟨P',again⟩ := AxisInterior.revisit Q.prime_q.one_lt s
  obtain ⟨C,hs⟩ := blocked P'
  obtain ⟨t,hsub,avoid⟩ := (again.and_eventually (prevent Q P' hs hε)).exists
  refine eventually_all.mpr fun g => ?_
  have no := avoid g
  rw [Repeated,not_frequently] at no
  filter_upwards [self_mem_nhdsWithin,tendsto_log_nhdsGT_zero.eventually no] with x hx hno
  by_contra! he
  apply hno
  intro y hy
  obtain ⟨hy',hxy⟩ := Batch.mem_window.mp hy
  exact he.trans (Finset.sum_le_sum_of_subset_of_nonneg (hsub x y hx hy' hxy)
    fun p _ _ => primeWeight_nonneg g p)

/-- Recover the actual one-core lower bound from the total mass. -/
theorem base_from_sketch (Q : DigitPrime K)
    (blocked : ∀ P : ScaleParams, ∃ C : ℕ,
      ∀ᶠ s in Scale.large Q.q P, ∀ g : Gal(K/ℚ), ¬ Supply (Q := Q) s g C 0 1)
    (s : Scale Q.q sa) (g : Gal(K/ℚ)) :
    Base s (Module.finrank ℚ K) (primeWeight g) := by
  let d := Module.finrank ℚ K
  let δ := 1 / (s.m:ℝ)^3
  let ε := (1 / (s.m:ℝ) - δ) / d
  have hd : 0 < d := Module.finrank_pos
  have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
  have hm : 1 < (s.m : ℝ) := one_lt_two.trans_le (by exact_mod_cast s.m_ge)
  have hε : 0 < ε := div_pos (sub_pos.mpr
    (one_div_lt_one_div_of_lt (one_pos.trans hm) (lt_self_pow₀ hm (by decide)))) hd'
  have hc : Fintype.card Gal(K/ℚ) = d := by
    rw [← Nat.card_eq_fintype_card,IsGalois.card_aut_eq_finrank]
  have mass := AxisLayer.band K s.core
    (show log Q.q - δ - ε < s.core.logLength from
      (sub_lt_self _ hε).trans_le s.regL.core_length)
  unfold Base
  filter_upwards [core_upper Q blocked s hε,mass] with x hx ht
  have hv : (d:ℝ) * ε ≤ 1 / (s.m:ℝ) - δ := (mul_div_cancel₀ _ hd'.ne').le
  exact recover_component hc hd hv ht (fun i => (hx i).le) g


#print axioms core_upper
#print axioms base_from_sketch
end OrbArithmetic
