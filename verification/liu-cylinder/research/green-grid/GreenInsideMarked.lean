import GreenInsideRoute
import GreenSignedError

/-! The earlier signed absolute reading applied to the Gaussian score.
The conditional theorem states every remaining input explicitly. -/
noncomputable section
namespace GreenInsideMarked
open FieldTarget NumberField PrimeHorn PrimeHorn.AllRanks GreenInsideRead GreenInsideRoute
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence.Tensor Primes Filter Real
local notation "K" => Discriminant23GaloisField

def bonus {n : ℕ} (m : GreenSignedError.Layer n) :=
  (3 * GreenSignedError.radius m - GreenSignedError.signed m)/4

theorem recover (z : ℝ) (n : ℕ) :
    bonus (GreenSignedError.layer z n) = max (-z) (z/2) := by
  rw [bonus,GreenSignedError.read_radius,GreenSignedError.read_signed]
  rcases le_total 0 z with h | h
  · rw [abs_of_nonneg h,max_eq_right (by linarith)]
    ring
  · rw [abs_of_nonpos h,max_eq_left (by linarith)]
    ring

theorem windows (P : PlaceChoices) (q b J : ℕ) (c lo hi L ℓ : ℝ) (depth : ℝ → ℕ) :
    Windows P q b J c lo hi L ℓ ↔
    let m := b^J
    let T := log (Xval b m)
    let read := fun w => AxisGaussian.read w (log q) (c*T) T ((log b/8)/2)
    ∀ t : ℝ, lo*T ≤ t → t+L ≤ hi*T →
      ∃ x, t ≤ x ∧ x+ℓ ≤ t+L ∧ ∀ u ∈ Set.Icc x (x+ℓ),
        log q/2 + 18*((b:ℝ)/m) ≤ read (total P) u +
          bonus (GreenSignedError.layer (read contrast u) (depth u)) := by
  simp only [Windows,score,recover]
  rw [show 3 * (log q/6 + 6*((b:ℝ)/(↑(b^J : ℕ)))) =
      log q/2 + 18*((b:ℝ)/(↑(b^J : ℕ))) by ring]

theorem conditional {A : Type} [Field A] [IsAlgClosed A]
    (P : PlaceChoices) (cheb : Chebotarev K) (Q : DigitPrime K)
    (H : ColdPrice A) (i : K →+* A) (hPF : H.ProductFormulaAt i)
    (build : ∀ (sa : ScaleParams) (J : ColdPrice (ZMod Q.q)),
      UnboundedGain Q sa (H.restrict i) J)
    (h : Supply P Q.q) : CofinalGreenRankArea P :=
  GreenInsideTransfer.compare P cheb Q H i hPF build (GreenInsideRoute.link P Q h)

#print axioms recover
#print axioms windows
#print axioms conditional
end GreenInsideMarked
