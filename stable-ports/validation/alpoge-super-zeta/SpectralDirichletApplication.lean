import SpectralBridge
import ERH.StableCompactDirichlet

namespace AlpogeSuperZeta

open SuperZeta

/-- A contact in the open spectral strip lies on the pulled-back critical line. -/
theorem spectral_contact_on_quarter_line {s : ℂ} (h₀ : 0 < s.re) (h₁ : s.re < 1 / 2)
    (hContact : UnitSpectrum.continuation s = Reference.entireCorrection 1 s) :
    s.re = 1 / 4 := by
  have hz := (UnitSpectrum.equality_iff_riemann_zero h₀ h₁).2.mp hContact
  have hD := ERH.StableCompactDirichlet.zeros_on_line 1 (1 : DirichletCharacter ℂ 1)
  rw [DirichletCharacter.LFunction_modOne_eq] at hD
  have hdouble : (2 * s).re = 2 * s.re := by simp [two_mul]
  have hpositive : 0 < (2 * s).re := by rw [hdouble]; linarith
  have hlt : (2 * s).re < 1 := by rw [hdouble]; linarith
  have hline := hD (2 * s) hpositive hlt hz
  rw [hdouble] at hline
  linarith

#check @spectral_contact_on_quarter_line
#print axioms spectral_contact_on_quarter_line

end AlpogeSuperZeta
