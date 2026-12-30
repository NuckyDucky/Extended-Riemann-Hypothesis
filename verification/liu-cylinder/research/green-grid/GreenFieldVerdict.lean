import GreenFieldLoss
import GreenFieldPulse

/-! Reverse direction of the reductions. Failure of RH somewhere forces
one overfield and one exponent, uniformly in relative window width. -/
noncomputable section
namespace GreenFieldVerdict
open FieldTarget DyadicPrimeWindow ArtinPrimitiveRootsConjecture Real
open PrimeHorn PrimeHorn.AllRanks GreenFieldPulse Filter
open OAI.NumberTheory.ExtendedRiemannHypothesis Primes
local notation "K₀" => Discriminant23GaloisField

def Persistent (L : Type) [Field L] [NumberField L] : Prop :=
  ∃ κ : ℝ, 0 < κ ∧ κ < 1/2 ∧ ∀ δ > (0:ℝ), ∃ t : ℝ, ∀ u ≥ t,
    limit L u ((1+δ)*u) (exp (κ*u)) < pairs L u ((1+δ)*u)

theorem persistent_iff (L : Type) [Field L] [NumberField L] :
    Persistent L ↔ ¬ budget L := by
  unfold Persistent budget
  push Not
  constructor
  · rintro ⟨κ,hk,hk',h⟩
    refine ⟨κ,hk,hk',fun δ hd => ?_⟩
    obtain ⟨t,ht⟩ := h δ hd
    exact ⟨t,fun u hu _ => ht u hu⟩
  · rintro ⟨κ,hk,hk',h⟩
    refine ⟨κ,hk,hk',fun δ hd => ?_⟩
    obtain ⟨t,ht⟩ := h δ hd
    exact ⟨max t 0,fun u hu => ht u ((le_max_left _ _).trans hu)
      ((le_max_right _ _).trans hu)⟩

theorem failure {K : Type*} [Field K] [NumberField K] (bad : ¬ DedekindZetaRH K) :
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : IsGalois ℚ L),
      (∃ ζ : L, IsPrimitiveRoot ζ 12) ∧ Nonempty (K₀ →ₐ[ℚ] L) ∧
      Persistent L ∧ ∀ depth : ℝ → ℝ → ℕ,
        GreenFieldTransfer.Failure (centeredSplitPrimeCellScore L) depth ∧
        ¬ GreenFieldGram.budget (centeredSplitPrimeCellScore L) depth := by
  by_contra h
  apply bad
  apply GreenFieldPulse.all_fields _ K
  intro L f nf gal root inc
  by_contra hb
  have no := mt (GreenFieldPulse.criterion L).mpr hb
  exact h ⟨L,f,nf,gal,root,⟨inc⟩,(persistent_iff L).mpr hb, fun d =>
    ⟨(GreenFieldTransfer.failure_iff _ d).mpr no,mt (GreenFieldGram.criterion _ d).mp no⟩⟩

theorem sextic_failure (P : PlaceChoices) (Q : DigitPrime K₀)
    (hD : ∀ χ : DirichletCharacter ℂ 23, StripZerosOnLine χ.LFunction)
    (bad : ¬ DedekindZetaRH K₀) :
    ∃ κ : ℝ, 0 < κ ∧ κ < 1/2 ∧ ∀ J, ∀ᶠ t in atTop,
      GreenReinforced.Strong P Q.q J t κ := by
  have hb : ¬ CofinalGreenRankArea P := fun h =>
    bad (sextic_rh_of_cofinal_volumes hD ((cofinal_green_rank_area_iff P).mp h))
  obtain ⟨κ,hk,hk',h⟩ := GreenInsideInner.forced P hb
  refine ⟨κ,hk,hk',fun J => ?_⟩
  filter_upwards [h J, (tendsto_pow_atTop_atTop_of_one_lt Q.prime_q.one_lt).eventually
      (eventually_ge_atTop 2)] with t ht hb'
  exact GreenReinforced.strengthen P hb' (ht Q.q Q.prime_q.two_le)

#print axioms persistent_iff
#print axioms failure
#print axioms sextic_failure
end GreenFieldVerdict
