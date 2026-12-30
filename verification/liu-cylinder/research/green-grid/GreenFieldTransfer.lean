import GreenFieldEnergy
import GreenInsideRequests
import GreenInsideMarked
import GreenReinforced
import SexticRootWindowAnalyticBridge

/-! The same comparison accepts different certificates at different powers.
The all-field application uses each overfield's own positive score. -/
noncomputable section
namespace GreenFieldTransfer
open FieldTarget NumberField PrimeHorn PrimeHorn.AllRanks Filter Real
open ArtinPrimitiveRootsConjecture DyadicPrimeWindow
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence.Tensor Primes
open GreenInsideRequests GreenFieldEnergy
local notation "K₀" => Discriminant23GaloisField

variable {L : Type} [Field L] [NumberField L]

def Alternative (L : Type) [Field L] [NumberField L] (q : ℕ) (sa : ScaleParams) (t : ℕ) : Prop :=
  let b := q^t
  let m := b^sa.J
  (sa.c ≤ 1/2 ∧ GreenInsideMenu.Local L b m q sa.c) ∨
  ∃ (g : Gal(L/ℚ)) (H : Band), RegularH b m sa.c H ∧
    Requests b m q H (Module.finrank ℚ L) (primeWeight g)

theorem alternate {q : ℕ} (hq : 1 < q) (sa : ScaleParams) :
    (∃ᶠ t in atTop, Alternative L q sa t) ↔
    (∃ᶠ t in atTop, GreenOffsetSmooth.witness L q sa t) := by
  simp only [Alternative,frequently_or_distrib]
  constructor
  · rintro (hm | hr)
    · exact GreenInsideMenu.frequent hq hm.exists.choose_spec.1 (hm.mono fun _ h => h.2)
    · refine hr.mono ?_
      rintro t ⟨g,H,hH,hR⟩
      exact ⟨g,H,hH,(GreenInsideRequests.criterion _ _ _ _ _ _ (primeWeight_nonneg g)).mpr hR⟩
  · intro h
    right
    refine h.mono ?_
    rintro t ⟨g,H,hH,hW⟩
    exact ⟨g,H,hH,(GreenInsideRequests.criterion _ _ _ _ _ _ (primeWeight_nonneg g)).mp hW⟩

def Exclusion (L : Type) [Field L] [NumberField L] (q : ℕ) : Prop :=
  ∀ sa : ScaleParams, ¬ ∃ᶠ t in atTop, Alternative L q sa t

theorem exclude {A : Type} [Field A] [IsAlgClosed A]
    (cheb : Chebotarev L) (Q : DigitPrime L)
    (H : ColdPrice A) (i : L →+* A) (hPF : H.ProductFormulaAt i)
    (build : ∀ (sa : ScaleParams) (J : ColdPrice (ZMod Q.q)),
      UnboundedGain Q sa (H.restrict i) J) : Exclusion L Q.q := by
  intro sa h
  obtain ⟨g,often⟩ := GreenOffsetSmooth.choose_direction Q.prime_q.one_lt sa
    ((alternate Q.prime_q.one_lt sa).mp h)
  obtain ⟨J,cap⟩ := GreenActivationFive.five cheb Q H i hPF
  obtain ⟨C,make⟩ := build sa J
  apply often
  filter_upwards [make 6,cap sa g C] with s data bound surplus
  obtain ⟨E,_,_,ι,_,n,_,V,lows,y,adm,hg⟩ := data
  exact (by norm_num : ¬ (6:ℝ) ≤ 5) (hg.trans (bound surplus adm))

def Failure (f : ℕ → ℝ) (depth : ℝ → ℝ → ℕ) : Prop :=
  ∃ κ : ℝ, 0 < κ ∧ κ < 1/2 ∧ ∀ δ > (0:ℝ), ∃ t : ℝ, ∀ u ≥ t, 0 ≤ u →
    let v := (1+δ)*u
    let B := exp (κ*u)
    let z := GreenSignedError.layer (net f u v) (depth u v)
    4*B*(B-GreenSignedError.restore z) < gap f u v

theorem failure_iff (f : ℕ → ℝ) (depth : ℝ → ℝ → ℕ) :
    Failure f depth ↔ ¬ CofinalPositiveCellArea f := by
  rw [← GreenFieldEnergy.criterion f depth]
  simp only [budget,marked,Failure]
  push Not
  rfl

theorem all_fields (depth : ℝ → ℝ → ℕ)
    (bridge : ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L],
      (∃ ζ : L, IsPrimitiveRoot ζ 12) → (K₀ →ₐ[ℚ] L) →
      ∃ Q : DigitPrime L, Exclusion L Q.q ∧
        (Failure (centeredSplitPrimeCellScore L) depth →
          ∃ sa : ScaleParams, ∃ᶠ t in atTop, Alternative L Q.q sa t))
    (K : Type*) [Field K] [NumberField K] : DedekindZetaRH K := by
  apply GreenFieldEnergy.all_fields depth _ K
  intro L _ _ _ root inc
  obtain ⟨Q,excl,link⟩ := bridge L root inc
  rw [GreenFieldEnergy.criterion]
  by_contra bad
  obtain ⟨sa,h⟩ := link ((failure_iff _ depth).mpr bad)
  exact excl sa h

theorem sextic (P : PlaceChoices) (Q : DigitPrime K₀) (excl : Exclusion K₀ Q.q)
    (hD : ∀ χ : DirichletCharacter ℂ 23, StripZerosOnLine χ.LFunction)
    (bridge : GreenReinforced.Supply P Q.q ∨
      (∀ κ : ℝ, 0 < κ → κ < 1/2 →
       (∀ J, ∀ᶠ t in atTop, GreenReinforced.Strong P Q.q J t κ) →
       ∃ sa : ScaleParams, ∃ᶠ t in atTop, Alternative K₀ Q.q sa t)) :
    DedekindZetaRH K₀ := by
  apply sextic_rh_of_cofinal_volumes hD
  apply (cofinal_green_rank_area_iff P).mp
  by_contra bad
  rcases bridge with hs|ha
  · obtain ⟨sa,h⟩ := (GreenInsideAudit.link_iff P Q).mp (GreenReinforced.link P Q hs) bad
    exact excl sa ((alternate Q.prime_q.one_lt sa).mpr h)
  · obtain ⟨κ,hk,hk',hh⟩ := GreenInsideInner.forced P bad
    have hh' : ∀ J, ∀ᶠ t in atTop, GreenReinforced.Strong P Q.q J t κ := by
      intro J
      filter_upwards [hh J, (tendsto_pow_atTop_atTop_of_one_lt Q.prime_q.one_lt).eventually
        (eventually_ge_atTop 2)] with t ht hb
      exact GreenReinforced.strengthen P hb (ht Q.q Q.prime_q.two_le)
    obtain ⟨sa,h⟩ := ha κ hk hk' hh'
    exact excl sa h

#print axioms alternate
#print axioms exclude
#print axioms failure_iff
#print axioms all_fields
#print axioms sextic
end GreenFieldTransfer
