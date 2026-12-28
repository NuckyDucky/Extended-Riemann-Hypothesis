import EnvelopeTag

/-! ## Every original scale has an eligible frequency

Uses the OpenAI math plane and price API, revision
0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.
-/
noncomputable section
namespace OrbArithmetic.Envelope
open Filter Real NumberField FieldTarget MeasureTheory
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.ExtendedRiemannHypothesis
open Primes Activation Activation.Extraction
open OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror (reflY reflY_zero reflY_one reflY_symm reflY_reflY reflY_eq)
open scoped Classical RealInnerProductSpace Topology
set_option linter.concreteInstances false
set_option maxRecDepth 5000
set_option maxHeartbeats 950000

variable {K : Type} [Field K] [NumberField K] {Q : DigitPrime K} {sa : ScaleParams}
  {s : Scale Q.q sa} {E ι X : Type} {n C : ℕ} {V : View Plane E}
  {a : ι → Low Q E} {y : Fin n → E → 𝓞 K}

variable {F κ : Type} {W : View Plane F} {b : κ → Low Q F} {z : Fin n → F → 𝓞 K}

theorem frequency (s : Scale Q.q sa) : s.core.carrier.Nonempty := by
  have hlog : 1 / 2 ≤ log Q.q := by
    have hq := log_le_log (by norm_num : (0:ℝ) < 2) (show (2:ℝ) ≤ Q.q by exact_mod_cast Q.prime_q.two_le)
    linarith only [Real.log_two_gt_d9,hq]
  have h : 1 / (s.m:ℝ)^3 ≤ 1/8 := one_div_le_one_div_of_le (by norm_num)
    (by exact_mod_cast show 8 ≤ s.m^3 from Nat.pow_le_pow_left s.m_ge 3)
  have pos : 0 < s.core.logLength := by linarith only [hlog,h,s.regL.core_length]
  have ne : s.core.intervals.Nonempty := by
    by_contra e
    simp [Band.logLength, Finset.not_nonempty_iff_eq_empty.mp e] at pos
  obtain ⟨i,hi⟩ := ne
  exact ⟨i.1,s.core.interval_subset hi ⟨le_rfl,(s.core.lt i hi).le⟩⟩

/-- The actual full values can always be supplied at the destinations. -/
theorem at_dest [Fintype ι] (s : Scale Q.q sa) (a : ι → Low Q E) :
    ∃ ℓ ∈ s.core.carrier, ∃ α : ℝ, 3/4 < α ∧ ∀ j, site α ℓ (a j) = (a j).dest := by
  obtain ⟨ℓ,hl⟩ := frequency s
  have pos := s.core.pos_of_mem hl
  obtain ⟨b,hb⟩ := (Set.finite_range (fun j => (a j).v * (a j).s / ℓ)).bddAbove
  refine ⟨ℓ,hl,max b 1,lt_of_lt_of_le (by norm_num) (le_max_right ..),?_⟩
  intro j
  have h : (a j).v ≤ max b 1 * ℓ / (a j).s := by
    rw [le_div_iff₀ (a j).s_pos,← div_le_iff₀ pos]
    exact (hb (Set.mem_range_self j)).trans (le_max_left ..)
  rw [site,depth,min_eq_left h]
  rfl

#print axioms frequency
#print axioms at_dest
end OrbArithmetic.Envelope
