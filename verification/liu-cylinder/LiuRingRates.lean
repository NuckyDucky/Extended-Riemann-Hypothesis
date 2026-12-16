import LiuRingPairs
import LiuDottieDepth

/-! Transport both the unconditional quadratic estimate and the conditional
target estimate to the actual signed coefficients read before averaging. -/
noncomputable section
namespace FieldTarget.RingPaint
open Real Filter Topology NumberField LiuPrime LiuAverage Spire Calibration
open scoped Classical

variable (K : Type) [Field K] [NumberField K]

theorem scaled (L : H) (x : ℝ) {R : ℝ} (hR : R ≠ 0)
    (δ T : ℝ) (i : ℕ) (P : Finset Nat.Primes) :
    measure K L x R δ T i P = (mass K δ T i P - 1/2) * LiuDifference.scale K := by
  rw [exact K L x hR,mass,sub_mul,LiuDifference.normalize]
  ring

/-- A single constant works for all the nonzero radii at every allowed shift. -/
theorem painted23_multiple {A : ℝ} (ha : 0 < A) :
    ∀ᶠ δ : ℝ in 𝓝[>] (0:ℝ), ∃ C : ℝ, 0 ≤ C ∧
      ∀ᶠ T : ℝ in atTop, ∀ i : ℕ, (i:ℝ)/T ≤ δ*T →
      ∀ P : Finset Nat.Primes, support δ T i P →
      ∀ (L : H) (x R : ℝ), R ≠ 0 →
        measure Base23 L x R δ T i P ≤ C*exp (-(A*δ^2*T)) := by
  filter_upwards [mass23_multiple ha] with δ h
  have hp := LiuDifference.positive Base23
  obtain ⟨C,hC,h⟩ := h
  refine ⟨C * LiuDifference.scale Base23, by positivity,h.mono ?_⟩
  intro T ht i hi P hP L x R hR
  rw [scaled _ _ _ hR,mul_right_comm C]
  exact mul_le_mul_of_nonneg_right (by linarith only [ht i hi P hP]) hp.le

/-- The inverse height selection meets the size conditions. The analytic
extension on this rectangle is the additional hypothesis. -/
theorem painted_at_selected {δ : ℝ} (hd : 0 < δ) (hδ : δ ≤ 1/10^7)
    (he : extendsOn (combined K) (depth δ) δ
      (SuperZeta.StirlingCorrection.dottieFlankHeight
        SuperZeta.StirlingCorrection.archivedDottieMidIm (Calibration.select δ))) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ T : ℝ in atTop,
      ∀ i : ℕ, (i:ℝ)/T ≤ δ*T →
      ∀ (P : Finset Nat.Primes) (L : H) (x R : ℝ), R ≠ 0 →
        measure K L x R δ T i P ≤ C*tolerance δ T := by
  rw [(selected hd hδ).2.2.1] at he
  have hp := LiuDifference.positive K
  obtain ⟨C,hC,h⟩ := field_estimate K hd (by linarith) he
  refine ⟨C * LiuDifference.scale K, by positivity,h.mono ?_⟩
  intro T ht i hi P L x R hR
  rw [scaled _ _ _ hR,mul_right_comm C]
  exact mul_le_mul_of_nonneg_right (by linarith only [ht i hi P]) hp.le

end FieldTarget.RingPaint
end
#print axioms FieldTarget.RingPaint.painted23_multiple
#print axioms FieldTarget.RingPaint.painted_at_selected
