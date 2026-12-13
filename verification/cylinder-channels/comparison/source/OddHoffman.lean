import OddBoundary
import OddCutoff
import OAI.NumberTheory.Transcendence.MixedTate.HoffmanBasis

/-!
# Independent readings starting at the half-pole

I use the pinned Hoffman joint theorem only here. The first coordinate
is a limit of uncorrected root bands. Every later coordinate subtracts
a convergent levelwise series from a convergent sum over actual roots.
-/

namespace SuperZeta.OddScale
open RelativeSeries UnitSpectrum Filter Topology Finset
noncomputable section
local notation "Qbar" => algebraicClosure ℚ ℂ

theorem readings_independent : AlgebraicIndependent Qbar readings :=
  transfer OAI.NumberTheory.Transcendence.MixedTate.Hoffman.algebraicIndependent_pi_oddZeta

theorem residue_independent : AlgebraicIndependent Qbar poleReadings :=
  pole_independent readings_independent

theorem spectral_pair (n : ℕ) :
    Transcendental Qbar (fullSample n) ∨ Transcendental Qbar (correctionSample n) :=
  one_of_two readings_independent n

theorem spectral_subfamily :
    ∃ s : Set ℕ, s.Infinite ∧
      (AlgebraicIndependent Qbar (fun i : s => fullSample i) ∨
       AlgebraicIndependent Qbar (fun i : s => correctionSample i)) :=
  infinite_side (independent_selection readings_independent)

def pairedReadings : Option ℕ → ℂ
  | none => (Real.pi : ℂ)⁻¹
  | some n => rootSum (arg n) - relative (arg n)

theorem sum_eq_full (n : ℕ) : rootSum (arg n) = fullSample n :=
  (sample_sum n).tsum_eq

theorem sum_eq_correction (n : ℕ) : relative (arg n) = correctionSample n := by
  apply relative_eq
  norm_num [arg]
  linarith [Nat.cast_nonneg (α := ℝ) n]

theorem paired_eq : pairedReadings = poleReadings := by
  funext i
  cases i with
  | none => rfl
  | some n =>
    rw [pairedReadings, sum_eq_full, sum_eq_correction]
    rfl

theorem paired_independent : AlgebraicIndependent Qbar pairedReadings :=
  paired_eq.symm ▸ residue_independent

theorem paired_selection :
    ∃ y : Option ℕ → ℂ, AlgebraicIndependent Qbar y ∧ y none = pairedReadings none ∧
      ∀ n : ℕ, y (some n) = rootSum (arg n) ∨ y (some n) = relative (arg n) := by
  simp only [sum_eq_full, sum_eq_correction]
  exact pole_selection residue_independent

/-- The leading datum, two corresponding limits and both conclusions
about the infinite family, in a form suitable for a single replay. -/
def HalfSpectrum : Prop :=
  ¬ Summable (fun j => squaredRoot j ^ (-(1/2:ℂ))) ∧
  HasHalfResidue GaussianSpectralTransfer.corrected (pairedReadings none) ∧
  HasHalfResidue continuation (pairedReadings none) ∧
  Tendsto (fun N : ℕ => (((∑ n ∈ Ico N (2*N), rawPair n) / (2*Real.log 2) : ℝ) : ℂ))
    atTop (𝓝 (pairedReadings none)) ∧
  AlgebraicIndependent Qbar pairedReadings ∧
  ∃ y : Option ℕ → ℂ, AlgebraicIndependent Qbar y ∧ y none = pairedReadings none ∧
    ∀ n : ℕ, y (some n) = rootSum (arg n) ∨ y (some n) = relative (arg n)

theorem half_spectrum : HalfSpectrum := by
  refine ⟨no_sum_half, corrected_half, full_half, ?_, paired_independent, paired_selection⟩
  simpa only [Function.comp_def, Complex.ofReal_inv, pairedReadings] using
    Complex.continuous_ofReal.continuousAt.tendsto.comp residue_from_pairs

end
end SuperZeta.OddScale
#print axioms SuperZeta.OddScale.readings_independent
#print axioms SuperZeta.OddScale.residue_independent
#print axioms SuperZeta.OddScale.spectral_pair
#print axioms SuperZeta.OddScale.spectral_subfamily
#print axioms SuperZeta.OddScale.sum_eq_full
#print axioms SuperZeta.OddScale.sum_eq_correction
#print axioms SuperZeta.OddScale.paired_eq
#print axioms SuperZeta.OddScale.paired_independent
#print axioms SuperZeta.OddScale.paired_selection
#print axioms SuperZeta.OddScale.half_spectrum
