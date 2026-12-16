import VorosShadowSpectrum

/-! Algebraic receiver for Voros equation (89), p. 688.
V and I are inputs; this does not prove their analytic construction,
convergence, or the Voros identity itself. The cross-multiplied form
keeps the precise sign of the missing 1/2 mode. -/
noncomputable section
namespace SuperZeta.Voros
open Complex

theorem bridge_of_eq89 (s V I : ℂ)
    (h : 2 * cos ((Real.pi:ℂ)*s) * V =
      -(((2:ℂ)^(2*s)-1)*riemannZeta (2*s)-(2:ℂ)^(2*s)) +
        sin (2*((Real.pi:ℂ)*s)) / (Real.pi:ℂ) * I) :
    Spectrum.riemannFactor s * riemannZeta (2*s) =
      2*(Real.pi:ℂ)^(-(2*s)) *
        ((2:ℂ)^(2*s) - 2*cos ((Real.pi:ℂ)*s)*V +
          sin (2*((Real.pi:ℂ)*s))/(Real.pi:ℂ)*I) := by
  rw [Spectrum.riemannFactor, h]
  ring

/-- Transport a corrected Dottie value, when supplied its actual reference
identity, into the cross-multiplied Voros formula. -/
theorem corrected_bridge (s D J V I : ℂ)
    (hd : D-J = Spectrum.riemannFactor s * riemannZeta (2*s))
    (hv : 2 * cos ((Real.pi:ℂ)*s) * V =
      -(((2:ℂ)^(2*s)-1)*riemannZeta (2*s)-(2:ℂ)^(2*s)) +
        sin (2*((Real.pi:ℂ)*s)) / (Real.pi:ℂ) * I) :
    D-J = 2*(Real.pi:ℂ)^(-(2*s)) *
      ((2:ℂ)^(2*s) - 2*cos ((Real.pi:ℂ)*s)*V +
        sin (2*((Real.pi:ℂ)*s))/(Real.pi:ℂ)*I) :=
  hd.trans (bridge_of_eq89 s V I hv)

end SuperZeta.Voros
#print axioms SuperZeta.Voros.bridge_of_eq89
#print axioms SuperZeta.Voros.corrected_bridge
