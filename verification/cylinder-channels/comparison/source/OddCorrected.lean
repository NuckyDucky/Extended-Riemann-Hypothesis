import OddSamples
import SuperZeta.GaussianSpectralTransfer

/-!
# Half-integer samples of the corrected Super Zeta spectrum

The implication here accepts the precise joint odd-zeta independence
statement as an input. All samples use the existing continued spectrum.
-/
namespace SuperZeta.OddScale
open GaussianSpectralTransfer
noncomputable section
local notation "Qbar" => algebraicClosure ℚ ℂ

def readings : Option ℕ → ℂ
  | none => Real.pi
  | some n => corrected (arg n)

theorem corrected_sample (n : ℕ) :
    corrected (arg n) = multiplier (some n) * source (some n) := by
  have h : corrected (arg n) =
      Spectrum.riemannFactor (arg n) * riemannZeta (2*arg n) := by
    simp [corrected,UnitSpectrum.continuation]
  rw [h,double_arg,multiplier,source]
  push_cast
  rfl

theorem corrected_formula (n : ℕ) :
    corrected (arg n) =
      2 * ((Real.pi : ℂ) ^ (2*n+3 : ℕ))⁻¹ *
      ((2:ℂ) ^ (2*n+3 : ℕ) - 1) * riemannZeta (2*n+3) := by
  rw [corrected_sample,factor,source]

theorem first : corrected (3/2) = 14 * riemannZeta 3 / (Real.pi : ℂ)^3 := by
  simpa [arg,div_eq_mul_inv,mul_comm,mul_left_comm,mul_assoc] using
    (show corrected (arg 0) = 14 * riemannZeta 3 / (Real.pi : ℂ)^3 by
      rw [corrected_formula]; norm_num; ring)

theorem second : corrected (5/2) = 62 * riemannZeta 5 / (Real.pi : ℂ)^5 := by
  convert corrected_formula 1 using 1
  · norm_num [arg]
  · norm_num
    ring

theorem third : corrected (7/2) = 254 * riemannZeta 7 / (Real.pi : ℂ)^7 := by
  convert corrected_formula 2 using 1
  · norm_num [arg]
  · norm_num
    ring

/-- π and every corrected odd half-integer sample are independent over
the algebraic numbers whenever π and the odd zeta values are. -/
theorem transfer (h : AlgebraicIndependent Qbar (fun
    | (none : Option ℕ) => (Real.pi : ℂ)
    | some n => riemannZeta (2*n+3))) : AlgebraicIndependent Qbar readings := by
  have hread : readings = (fun i => multiplier i * source i) := by
    funext i
    cases i with
    | none => simp [readings,multiplier,source]
    | some n => exact corrected_sample n
  rw [hread]
  exact normalized h

/-- Every sample forces transcendence on at least one side of the
unsubtracted pair. This disjunction does not choose the same side for all n. -/
theorem one_of_two (h : AlgebraicIndependent Qbar readings) (n : ℕ) :
    Transcendental Qbar (UnitSpectrum.continuation (arg n)) ∨
      Transcendental Qbar (Reference.entireCorrection 1 (arg n)) := by
  by_cases hz : IsAlgebraic Qbar (UnitSpectrum.continuation (arg n))
  · exact Or.inr fun hj => h.transcendental (some n) (hz.sub hj)
  · exact Or.inl hz

end
end SuperZeta.OddScale
#print axioms SuperZeta.OddScale.corrected_sample
#print axioms SuperZeta.OddScale.corrected_formula
#print axioms SuperZeta.OddScale.first
#print axioms SuperZeta.OddScale.second
#print axioms SuperZeta.OddScale.third
#print axioms SuperZeta.OddScale.transfer
#print axioms SuperZeta.OddScale.one_of_two
