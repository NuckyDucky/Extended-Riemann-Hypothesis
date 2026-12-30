import GreenInsideBudget
import GreenOffsetSmooth

/-! Conditional comparison only. The prime-weight construction required
by Link is an explicit premise. The preceding cylinder proofs do not
use the gain comparison. -/
noncomputable section
namespace GreenInsideTransfer
open PrimeHorn PrimeHorn.AllRanks FieldTarget GreenInsideChoice GreenInsideClasses
open GreenWordFailure (Runs)
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence.Tensor NumberField Primes Filter

def Test (P : PlaceChoices) (κ δ u : ℝ) : Prop :=
  let v := (1+δ)*u
  Real.exp (κ*u) < advantage P u v ∧ Runs 1 κ δ u ∧ Runs (-1) κ δ u ∧
    ∀ a b η : ℝ, 3*(a+b)-η ≤ plain P u v →
      Real.exp (κ*u)/2 - η/6 < I P 1 u v - a ∨
      Real.exp (κ*u)/2 - η/6 < C P (-1) u v - b

theorem forced (P : PlaceChoices) (bad : ¬ CofinalGreenRankArea P) :
    ∃ κ : ℝ, 0 < κ ∧ κ < 1/2 ∧ ∀ δ : ℝ, 0 < δ → ∃ t : ℝ, ∀ u ≥ t, Test P κ δ u := by
  obtain ⟨κ,hk,hk',h⟩ := GreenInsideChoice.failure P bad
  refine ⟨κ,hk,hk',fun δ hd => ?_⟩
  obtain ⟨t,ht⟩ := h δ hd
  refine ⟨t,fun u hu => ?_⟩
  obtain ⟨ha,hp,hn⟩ := ht u hu
  exact ⟨ha,hp,hn,fun a b η hT => GreenInsideBudget.calibrated P ha hT⟩

variable {K A : Type} [Field K] [NumberField K] [Field A] [IsAlgClosed A]

/-- The missing passage to a common smooth weight on a regular dilation band. -/
def Link (P : PlaceChoices) (Q : DigitPrime K) : Prop :=
  ∀ κ : ℝ, 0 < κ → κ < 1/2 →
    (∀ δ : ℝ, 0 < δ → ∃ t : ℝ, ∀ u ≥ t, Test P κ δ u) →
    ∃ sa : ScaleParams, ∃ᶠ t in atTop, GreenOffsetSmooth.witness K Q.q sa t

theorem compare (P : PlaceChoices) (cheb : Chebotarev K) (Q : DigitPrime K)
    (H : ColdPrice A) (i : K →+* A) (hPF : H.ProductFormulaAt i)
    (build : ∀ (sa : ScaleParams) (J : ColdPrice (ZMod Q.q)),
      UnboundedGain Q sa (H.restrict i) J)
    (link : Link P Q) : CofinalGreenRankArea P := by
  by_contra bad
  obtain ⟨κ,hk,hk',tests⟩ := forced P bad
  obtain ⟨sa,hs⟩ := link κ hk hk' tests
  obtain ⟨g,often⟩ := GreenOffsetSmooth.choose_direction Q.prime_q.one_lt sa hs
  obtain ⟨J,cap⟩ := GreenActivationFive.five cheb Q H i hPF
  obtain ⟨C,make⟩ := build sa J
  apply often
  filter_upwards [make 6,cap sa g C] with s data bound surplus
  obtain ⟨E,_,_,ι,_,n,_,V,lows,y,adm,hg⟩ := data
  exact (by norm_num : ¬ (6:ℝ) ≤ 5) (hg.trans (bound surplus adm))

theorem from_original (P : PlaceChoices) (cheb : Chebotarev K) (Q : DigitPrime K)
    (hq : 1000000 ≤ Q.q) (H : ColdPrice A) (i : K →+* A) (hPF : H.ProductFormulaAt i)
    (geom : GainLowerBound) (link : Link P Q) : CofinalGreenRankArea P :=
  compare P cheb Q H i hPF (fun sa J => geom K Q hq sa (H.restrict i) J) link

#print axioms forced
#print axioms compare
#print axioms from_original
end GreenInsideTransfer
