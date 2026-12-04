import SuperZeta.Reciprocal
import SuperZeta.Dottie
import DottieMarkedHeight
import SuperZeta.UnitSpectrum

namespace SuperZeta.Reciprocal

open Complex
open scoped ComplexConjugate Topology NNReal

theorem portedOriginal_fixed_return_multiplier :
    ∀ {L P M : ℂ} (hp : step L (P, M) = (P, M)),
    scalarReturn L P = P ∧
    deriv (scalarReturn L) P = (lifts L (P, M)).1 * (lifts L (P, M)).2 :=
  @_root_.SuperZeta.Reciprocal.fixed_return_multiplier
#check @portedOriginal_fixed_return_multiplier
#print axioms portedOriginal_fixed_return_multiplier

end SuperZeta.Reciprocal

namespace SuperZeta.Dottie

open SuperZeta.Reciprocal
open scoped Topology

theorem portedOriginal_existsUnique_dottie :
    ∃! d : ℝ, d ∈ Set.Ioo 0 (Real.pi/2) ∧ d = Real.cos d :=
  @_root_.SuperZeta.Dottie.existsUnique_dottie
#check @portedOriginal_existsUnique_dottie
#print axioms portedOriginal_existsUnique_dottie

theorem portedOriginal_stationary_iff_dottie :
    ∀ {u : ℝ} (hu : u ∈ Set.Ioo 0 (Real.pi/2)),
    deriv height u = 0 ↔ u = Real.cos u :=
  @_root_.SuperZeta.Dottie.stationary_iff_dottie
#check @portedOriginal_stationary_iff_dottie
#print axioms portedOriginal_stationary_iff_dottie

theorem portedOriginal_dottie_fixed_multiplier :
    ∀ {d : ℝ} (hd : d ∈ Set.Ioo 0 (Real.pi/2)) (he : d = Real.cos d),
    step (parameter d) (phasePair d) = phasePair d ∧
    deriv (scalarReturn (parameter d)) (phasePair d).1 = 1 ∧
    height d = Real.exp (-Real.sin d) :=
  @_root_.SuperZeta.Dottie.dottie_fixed_multiplier
#check @portedOriginal_dottie_fixed_multiplier
#print axioms portedOriginal_dottie_fixed_multiplier

theorem portedOriginal_dottie_curvature_neg :
    ∀ {d : ℝ} (hd : d ∈ Set.Ioo 0 (Real.pi/2))
    (he : d = Real.cos d),
    deriv (deriv height) d < 0 :=
  @_root_.SuperZeta.Dottie.dottie_curvature_neg
#check @portedOriginal_dottie_curvature_neg
#print axioms portedOriginal_dottie_curvature_neg

end SuperZeta.Dottie

namespace SuperZeta.StirlingCorrection

open Complex Function Set SuperZeta.Reciprocal
open scoped Topology

theorem portedOriginal_height_from_marked_arrow :
    ∀ (p k : ℕ) (x : ℝ) {y : ℝ} (hy : 0 < y),
    dottieModulusHeight p k (dottieLogModulus x y) =
      2*Real.pi*(k:ℝ) / Real.log (‖(⟨x,y⟩ : ℂ)‖^p / y^p) :=
  @_root_.SuperZeta.StirlingCorrection.height_from_marked_arrow
#check @portedOriginal_height_from_marked_arrow
#print axioms portedOriginal_height_from_marked_arrow

theorem portedOriginal_ordered_clock_640 :
    ∀ {L P Q : ℂ}
    (hP : minimalPeriod (scalarReturn L) P = 320)
    (hQ : minimalPeriod (scalarReturn (-L)) Q = 320),
    minimalPeriod (step L) (P,Q) = 640 :=
  @_root_.SuperZeta.StirlingCorrection.ordered_clock_640
#check @portedOriginal_ordered_clock_640
#print axioms portedOriginal_ordered_clock_640

theorem portedOriginal_dottie_height_covers_witness_band :
    ∀ {w : ℂ}
    (hre : w.re ∈ Icc (1/2 + 1/2048) (1/2 + 63/2048))
    (him : w.im + 1/512 ∈ Icc (dottieHeight - 10^8) (dottieHeight + 10^8)),
    ∃! x : ℝ,
      0 < x ∧
      x ∈ Icc (archivedDottieFlank - dottieFlankWidth)
        (archivedDottieFlank + dottieFlankWidth) ∧
      dottieHeightAtFlank x = w.im + 1/512 ∧
      w ∈ Metric.closedBall (QuarticModel.archivedRightCenter (dottieHeightAtFlank x))
        (31/2048) :=
  @_root_.SuperZeta.StirlingCorrection.dottie_height_covers_witness_band
#check @portedOriginal_dottie_height_covers_witness_band
#print axioms portedOriginal_dottie_height_covers_witness_band

theorem portedOriginal_dottie_band_selects_marked_returns :
    ∀ {w : ℂ}
    (hre : w.re ∈ Icc (1/2 + 1/2048) (1/2 + 63/2048))
    (him : w.im + 1/512 ∈ Icc (dottieHeight - 10^8) (dottieHeight + 10^8))
    (hmarked : ∀ x ∈ Icc (archivedDottieFlank - dottieFlankWidth)
        (archivedDottieFlank + dottieFlankWidth), ∀ right : Bool,
        ∃ P Q, MarkedDottiePair (dottieWitnessLift right x) P Q (dottieWitnessWinding right)),
    ∃ x, dottieHeightAtFlank x = w.im + 1/512 ∧
      w ∈ Metric.closedBall (QuarticModel.archivedRightCenter (dottieHeightAtFlank x)) (31/2048) ∧
      ∀ right : Bool, ∃ P Q,
        MarkedDottiePair (dottieWitnessLift right x) P Q (dottieWitnessWinding right) ∧
        minimalPeriod (step (dottieWitnessLift right x)) (P,Q) = 640 :=
  @_root_.SuperZeta.StirlingCorrection.dottie_band_selects_marked_returns
#check @portedOriginal_dottie_band_selects_marked_returns
#print axioms portedOriginal_dottie_band_selects_marked_returns

end SuperZeta.StirlingCorrection

namespace SuperZeta.UnitSpectrum

open Set

theorem portedOriginal_root_hasSum :
    ∀ {s : ℂ} (hs : 1/2 < s.re) (hu : s.re < 1),
    HasSum (fun j => (squaredRoot j)^(-s)) (continuation s) :=
  @_root_.SuperZeta.UnitSpectrum.root_hasSum
#check @portedOriginal_root_hasSum
#print axioms portedOriginal_root_hasSum

theorem portedOriginal_equality_iff_riemann_zero :
    ∀ {s : ℂ} (h₀ : 0 < s.re) (h₁ : s.re < 1/2),
    AnalyticAt ℂ continuation s ∧
    (continuation s = Reference.entireCorrection 1 s ↔ riemannZeta (2*s) = 0) :=
  @_root_.SuperZeta.UnitSpectrum.equality_iff_riemann_zero
#check @portedOriginal_equality_iff_riemann_zero
#print axioms portedOriginal_equality_iff_riemann_zero

end SuperZeta.UnitSpectrum
