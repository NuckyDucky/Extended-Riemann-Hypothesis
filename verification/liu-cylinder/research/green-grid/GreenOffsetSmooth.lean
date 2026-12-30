import GreenOffsetTransfer
import OrbitAny

/-! The smooth test can be chosen on an unbounded subsequence of powers.
Its Frobenius direction may vary between powers. One direction and one
weight function still serve the entire chosen band at a successful power.
Uses the regular scale and rounding interfaces of the OpenAI comparison. -/
noncomputable section
namespace GreenOffsetSmooth
open PrimeHorn PrimeHorn.AllRanks FieldTarget GreenOffsetDecision GreenOffsetTransfer
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence.Tensor NumberField Primes Filter

variable {K A : Type} [Field K] [NumberField K] [Field A] [IsAlgClosed A]

def witness (K : Type) [Field K] [NumberField K] (q : ℕ) (sa : ScaleParams) (t : ℕ) : Prop :=
  ∃ (g : Gal(K/ℚ)) (H : Band),
    RegularH (q^t) ((q^t)^sa.J) sa.c H ∧
    Smoothed (q^t) ((q^t)^sa.J) q H (Module.finrank ℚ K) (primeWeight g)

theorem choose_direction {q : ℕ} (hq : 1 < q) (sa : ScaleParams)
    (hs : ∃ᶠ t in atTop, witness K q sa t) :
    ∃ g : Gal(K/ℚ), ∃ᶠ s in Scale.large q sa, s.Excess g := by
  apply frequently_exists.mp
  rw [Scale.large,frequently_comap,frequently_atTop]
  intro b₀
  have ht := tendsto_pow_atTop_atTop_of_one_lt hq
  obtain ⟨t,⟨g,H,hH,hsm⟩,⟨h₀,h₂⟩,hround⟩ :=
    (hs.and_eventually (ht.eventually
      (((eventually_ge_atTop b₀).and (eventually_ge_atTop 2)).and
        (OrbitAny.rounded q sa.J hq)))).exists
  obtain ⟨L,core,hL,hex⟩ := hround H _ _ hH.subset
    (primeWeight_nonneg _) (primeWeight_le _) hsm
  let s : Scale q sa :=
    ⟨q^t,(q^t)^sa.J,t*sa.J,h₂,rfl,(pow_mul ..).symm,L,core,H,hL,hH⟩
  refine ⟨_,h₀,s,rfl,g⁻¹,?_⟩
  rw [Scale.Excess,inv_inv]
  exact hex

/-- The remaining arithmetic input in this route. All offsets have already
been averaged out on the left. The right concerns the individual prime weights. -/
def Link (P : PlaceChoices) (Q : DigitPrime K) : Prop :=
  ∀ η : ℝ, 0 < η → η < 1/2 →
    (∀ δ : ℝ, 0 < δ → ∃ t : ℝ, ∀ a ≥ t, exceeds P η δ a) →
    ∃ sa : ScaleParams, ∃ᶠ t in atTop, witness K Q.q sa t

theorem to_excess (P : PlaceChoices) (Q : DigitPrime K) (link : Link P Q) :
    ToExcess P Q := by
  intro η hp hh h
  obtain ⟨sa,hs⟩ := link η hp hh h
  exact ⟨sa,choose_direction Q.prime_q.one_lt sa hs⟩

theorem sufficient (P : PlaceChoices) (cheb : Chebotarev K) (Q : DigitPrime K)
    (H : ColdPrice A) (i : K →+* A) (hPF : H.ProductFormulaAt i)
    (build : ∀ (sa : ScaleParams) (J : ColdPrice (ZMod Q.q)),
      UnboundedGain Q sa (H.restrict i) J)
    (link : Link P Q) : CofinalGreenRankArea P :=
  GreenOffsetTransfer.compare P cheb Q H i hPF build (to_excess P Q link)

#print axioms choose_direction
#print axioms to_excess
#print axioms sufficient
end GreenOffsetSmooth
