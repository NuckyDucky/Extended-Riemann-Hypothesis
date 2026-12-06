import QuarticVerifiedKernel
import QuarticStageCertificate
import QuarticCrossAnalysis
import StageAudit
import QuarticDirectSign
import Smoke

/-! Original source telescopes at the archived proof pin. -/

section
namespace QuarticKernel

theorem portedOriginal_actual_checked_shells_kernel :
    (∀ j : ℕ, 0 < j → j ≤ 33554432 → 1 ≤ prefixSum j) ∧
      BinsCorrect 0 actualBins ∧ prefixSum 33554432 = 17505 :=
  @_root_.QuarticKernel.actual_checked_shells_kernel
end QuarticKernel
end

section
namespace QuarticKernel

theorem portedOriginal_actual_cells_kernel :
    checkCoreCells = true :=
  @_root_.QuarticKernel.actual_cells_kernel
end QuarticKernel
end

section
namespace QuarticKernel

theorem portedOriginal_actual_quartic_certificate_kernel :
    GaussianSideSign.Certificate completedQuarticKernel kernel :=
  @_root_.QuarticKernel.actual_quartic_certificate_kernel
end QuarticKernel
end

section
namespace QuarticKernel

theorem portedOriginal_verified_quartic_direction_kernel :
    ∀ {a t : ℝ} (ha : |a| ≤ 1/20) (ht : |t| ≤ 27/100),
    (completedQuarticKernel (GaussianSideSign.point a t)).im =
      a*t*GaussianSideIntegral.slope kernel a t ∧ 400000 < GaussianSideIntegral.slope kernel a t :=
  @_root_.QuarticKernel.verified_quartic_direction_kernel
end QuarticKernel
end

section
namespace QuarticKernel

theorem portedOriginal_verified_quartic_zero_on_line_kernel :
    ∀ {a t : ℝ} (ha : |a| ≤ 1/20) (ht : |t| ≤ 27/100)
    (hz : completedQuarticKernel (GaussianSideSign.point a t) = 0),
    (GaussianSideSign.point a t).re = 1/2 :=
  @_root_.QuarticKernel.verified_quartic_zero_on_line_kernel
end QuarticKernel
end

section
namespace QuarticKernel
open MeasureTheory Set
open GaussianSideIntegral

theorem portedOriginal_direct_mellin_reading :
    ∀ (reflection : ∀ t : ℝ, 0 < t → theta (t/scale) = t⁻¹ * theta (t⁻¹/scale))
    (prefixPositive : ∀ j : ℕ, 0 < j → j ≤ 33554432 → 1 ≤ prefixSum j)
    (lower : 400000 + (1:ℝ)/10^10 < ∫ x in Icc (0:ℝ) 18, mass x * (sineFloor x - 1/25))
    {a t : ℝ} (ha : |a| ≤ 1/20) (ht : |t| ≤ 27/100),
    (mellin (fun x : ℝ => (theta (x/scale) : ℂ)) (GaussianSideSign.point a t)).im =
      a*t*GaussianSideIntegral.slope kernel a t ∧ 400000 < GaussianSideIntegral.slope kernel a t :=
  @_root_.QuarticKernel.direct_mellin_reading
end QuarticKernel
end

section
namespace QuarticUseCheck
open QuarticKernel SuperZeta

theorem portedOriginal_right_reading :
    1000 < (completedQuarticKernel (GaussianSideSign.point (1 / 100) (1 / 4))).im :=
  @_root_.QuarticUseCheck.right_reading
end QuarticUseCheck
end

section
namespace QuarticUseCheck
open QuarticKernel SuperZeta

theorem portedOriginal_left_reading :
    (completedQuarticKernel (GaussianSideSign.point (-1 / 100) (1 / 4))).im < -1000 :=
  @_root_.QuarticUseCheck.left_reading
end QuarticUseCheck
end

section
namespace QuarticUseCheck
open QuarticKernel SuperZeta

theorem portedOriginal_center_reading :
    (completedQuarticKernel (GaussianSideSign.point 0 (1 / 4))).im = 0 :=
  @_root_.QuarticUseCheck.center_reading
end QuarticUseCheck
end

section
namespace QuarticUseCheck
open QuarticKernel SuperZeta

theorem portedOriginal_opposite_readings :
    (completedQuarticKernel (GaussianSideSign.point (-1 / 100) (1 / 4))).im =
      -(completedQuarticKernel (GaussianSideSign.point (1 / 100) (1 / 4))).im :=
  @_root_.QuarticUseCheck.opposite_readings
end QuarticUseCheck
end

section
namespace SuperZeta.QuarticStageAxes
open QuarticOrderedTurns

theorem portedOriginal_verified_stage_chain :
    ∃ l : Launch, Verification l :=
  @_root_.SuperZeta.QuarticStageAxes.verified_stage_chain
end SuperZeta.QuarticStageAxes
end

section
namespace SuperZeta.QuarticHeightAssembly
open Complex Filter Set QuarticStageAxes
open scoped Topology

theorem portedOriginal_spectral_matches_on_line_of_cofinal_counts :
    ∀ (T : ℕ → ℝ) (zeros : ℕ → Finset {w : ℂ // (0 < w.re ∧ w.re < 1) ∧ riemannZeta w = 0})
    (cofinal : ∀ t : ℝ, ∃ n, t ≤ T n)
    (complete : ∀ (w : {w : ℂ // (0 < w.re ∧ w.re < 1) ∧ riemannZeta w = 0}) n,
      |w.val.im| ≤ T n → w ∈ zeros n)
    (counts : ∀ n, (zeros n).card =
      ((zeros n).filter (fun w => w.val.re = 1 / 2)).card)
    {s : ℂ} (h₀ : 0 < s.re) (h₁ : s.re < 1 / 2) (hs : spectralMatch s),
    s.re = 1 / 4 :=
  @_root_.SuperZeta.QuarticHeightAssembly.spectral_matches_on_line_of_cofinal_counts
end SuperZeta.QuarticHeightAssembly
end

section
namespace SuperZeta.QuarticHeightAssembly
open Complex Filter Set QuarticStageAxes
open scoped Topology

theorem portedOriginal_field_strip_rh_of_ring_localization :
    ∀ {field G : ℂ → ℂ}
    (l : Launch) (d : GaussianSpectralTransfer.FactorizationData field G)
    (hG : Differentiable ℂ G)
    (hseries : ∀ w : ℂ, 2 < w.re → G w = QuarticKernel.normSeries w)
    (hR : ∀ w : ℂ, 0 < w.re → w.re < 1 → riemannZeta w = 0 → w.re = 1 / 2)
    (hB : ∀ w : ℂ, 0 < w.re → w.re < 1 → GaussianSpectralTransfer.beta w = 0 → w.re = 1 / 2)
    (locate : ∀ w : ℂ, 0 < w.re → w.re < 1 → w.re ≠ 1 / 2 → G w = 0 →
      w ∈ GaussianRingMidpoint.rightRing ∨
        RingReversibility.mirror w ∈ GaussianRingMidpoint.rightRing)
    (survives : ∀ w ∈ GaussianRingMidpoint.rightRing,
      (stageValue l w).re ≠ 0 ∨ (stageValue l w).im ≠ 0),
    ∀ w : ℂ, 0 < w.re → w.re < 1 → field w = 0 → w.re = 1 / 2 :=
  @_root_.SuperZeta.QuarticHeightAssembly.field_strip_rh_of_ring_localization
end SuperZeta.QuarticHeightAssembly
end

section
namespace SuperZeta.QuarticCrossAnalysis
open Complex QuarticOrderedTurns QuarticStageAxes QuarticHeightAssembly

theorem portedOriginal_outer_circle_cross_analysis :
    ∀ (l : Launch) {T : ℝ} (hT : 203 ≤ T)
    {w : ℂ} (hw : w ∈ Metric.sphere (GaussianDiskCount.rightCenter T) (31 / 2048)),
    ∃ x : QuarticTurn.Input, x.val = w ∧
      |w.im - (T - 1 / 512)| ≤ 31 / 2048 ∧
      let qm := reading (QuarticTurn.chart (ReflectedGaussianReading.reflectedInput x))
      let q := reading (QuarticTurn.chart x)
      (QuarticTurn.chart.symm (QuarticTurn.chart x)).val = w ∧
      (spectralMatch (w / 2) ↔ riemannZeta w = 0) ∧
      ij q - ji q = pack ⟨2 * (HiddenQuarticQuaternion.total w).im, 0⟩
        ⟨0, 2 * (stageValue l w).re⟩ ∧
      jk q - kj q = pack (2 * Complex.I * star (stageValue l w)) 0 ∧
      (J * qm).imJ = (J * q).imJ ∧ (J * qm).imK = -(J * q).imK :=
  @_root_.SuperZeta.QuarticCrossAnalysis.outer_circle_cross_analysis
end SuperZeta.QuarticCrossAnalysis
end
