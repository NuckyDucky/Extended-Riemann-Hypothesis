import GreenOffsetDecision
import GreenActivationFive

/-! Two conditional comparisons with the original arithmetic argument.
Given the tensor inputs, the second asks for frequent prime excess in the failure case.
It does not identify an offset with a Frobenius element. -/
noncomputable section
namespace GreenOffsetTransfer
open PrimeHorn PrimeHorn.AllRanks FieldTarget GreenOffsetDecision
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence.Tensor NumberField Primes Filter

/-- One possible numerical bridge. Payment by the gain is a hypothesis. -/
theorem payment (P : PlaceChoices) {u v η G : ℝ} (hu : 0 ≤ u) (hv : u ≤ v)
    (paid : lag P u v / 2 ≤ Real.exp (η*u) * G) (cap : G ≤ 5) :
    area P u v ≤ 4*(u+3) + 5*Real.exp (η*u) := by
  have h := paid.trans (mul_le_mul_of_nonneg_left cap (Real.exp_pos _).le)
  linarith only [(sandwich P u v hu hv).1,h]

variable {K A : Type} [Field K] [NumberField K] [Field A] [IsAlgClosed A]

/-- The arithmetic implication required in this comparison. Its antecedent
is a signed lag test, and the consequent has the original regular scales. -/
def ToExcess (P : PlaceChoices) (Q : DigitPrime K) : Prop :=
  ∀ η : ℝ, 0 < η → η < 1/2 →
    (∀ δ : ℝ, 0 < δ → ∃ t : ℝ, ∀ a ≥ t, exceeds P η δ a) →
    ∃ (sa : ScaleParams) (g : Gal(K/ℚ)), ∃ᶠ s in Scale.large Q.q sa, s.Excess g

/-- Failure supplies one family of excess scales, and the original geometric
construction only has to beat five on a single common scale. -/
theorem compare (P : PlaceChoices) (cheb : Chebotarev K) (Q : DigitPrime K)
    (H : ColdPrice A) (i : K →+* A) (hPF : H.ProductFormulaAt i)
    (build : ∀ (sa : ScaleParams) (J : ColdPrice (ZMod Q.q)),
      UnboundedGain Q sa (H.restrict i) J)
    (link : ToExcess P Q) : CofinalGreenRankArea P := by
  by_contra bad
  obtain ⟨η,hp,hh,large⟩ := persistent P bad
  obtain ⟨sa,g,often⟩ := link η hp hh large
  obtain ⟨J,cap⟩ := GreenActivationFive.five cheb Q H i hPF
  obtain ⟨C,make⟩ := build sa J
  apply often
  filter_upwards [make 6,cap sa g C] with s data bound surplus
  obtain ⟨E,_,_,ι,_,n,_,V,lows,y,adm,hg⟩ := data
  exact (by norm_num : ¬ (6:ℝ) ≤ 5) (hg.trans (bound surplus adm))

/-- The geometric theorem is supplied as a premise, separate from the new link. -/
theorem from_original (P : PlaceChoices) (cheb : Chebotarev K) (Q : DigitPrime K)
    (hq : 1000000 ≤ Q.q) (H : ColdPrice A) (i : K →+* A) (hPF : H.ProductFormulaAt i)
    (geom : GainLowerBound) (link : ToExcess P Q) : CofinalGreenRankArea P :=
  compare P cheb Q H i hPF (fun sa J => geom K Q hq sa (H.restrict i) J) link

#print axioms payment
#print axioms compare
#print axioms from_original
end GreenOffsetTransfer
