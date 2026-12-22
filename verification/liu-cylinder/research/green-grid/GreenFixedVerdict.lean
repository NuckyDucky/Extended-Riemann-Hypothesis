import GreenFixedCoverage

/-! Plan A for the fixed cylinder. The estimate is equivalent to the field
budget. Its universal form implies the all-field conclusion. -/
noncomputable section
namespace GreenFixedVerdict
open FieldTarget DyadicPrimeWindow Finset Real ArtinPrimitiveRootsConjecture
open GreenFixedRun GreenFixedMany GreenFixedCommon GreenFixedCharge GreenFixedAverage
open GreenFixedCoverage GreenFixedBudget GreenFixedPaint GreenWaveCell
local notation "K₀" => Discriminant23GaloisField
variable (L : Type) [Field L] [NumberField L] {κ δ u : ℝ}

def Paid (κ δ u : ℝ) (G : ℕ → ℕ → ℕ) : Prop :=
  baseline (top δ u) (coverage L κ δ u G) ≤
    splitMass L (top δ u) (coverage L κ δ u G) + exp (κ*u)/8

def Plan : Prop := ∀ κ : ℝ, 0 < κ → κ < 1/2 → ∃ δ > 0, ∀ t : ℝ, ∃ u ≥ t,
  ∃ G : ℕ → ℕ → ℕ, Allowed L κ δ u G ∧ Paid L κ δ u G

theorem criterion : Plan L ↔ GreenFieldPulse.budget L := by
  rw [← GreenFixedAverage.criterion]
  constructor
  · intro p κ hk hk'
    obtain ⟨δ,hd,h⟩ := p κ hk hk'
    refine ⟨δ,hd,fun t => ?_⟩
    obtain ⟨u,hu,G,hg,hp⟩ := h t
    exact ⟨u,hu,G,hg,(price L G hg).mpr hp⟩
  · intro p κ hk hk'
    obtain ⟨δ,hd,h⟩ := p κ hk hk'
    refine ⟨δ,hd,fun t => ?_⟩
    obtain ⟨u,hu,G,hg,hp⟩ := h t
    exact ⟨u,hu,G,hg,(price L G hg).mp hp⟩

theorem signed_iff : Plan L ↔ GreenFixedBudget.Plan L := by
  rw [criterion,GreenFixedBudget.criterion]

structure Pressure (κ δ u : ℝ) : Prop where
  many : exp ((1/2+κ)*u)/4 < ((ends L κ δ u).card : ℝ)
  mass : exp (κ*u)/4 < ∑ i ∈ ends L κ δ u, weights δ u i * centeredSplitPrimeCellScore L i
  history : ∀ i ∈ ends L κ δ u, steps L κ u ≤ i ∧
    ∀ l ≤ steps L κ u, i-l ∈ s u ((1+δ)*u) ∧
      exp ((1/2+κ)*u)/8 < centeredSplitPrimeCellScore L (i-l)
  one : ∃ a : ℕ, ∀ l ≤ steps L κ u, a+l ∈ s u ((1+δ)*u) ∧
    exp ((1/2+κ)*u)/4 < centeredSplitPrimeCellScore L (a+l)
  paint : ∀ g : ℕ → ℕ, linked (steps L κ u) g (u+1) (stop δ u) →
    exp (κ*u)/2 < reading (centeredSplitPrimeCellScore L) (u+1) (stop δ u) g ∧
    ∀ t : GreenMeanTree.Tree,
      Builds (block (centeredSplitPrimeCellScore L) (u+1) (stop δ u) g)
        ((s (u+1) (stop δ u)).image g) t → ∀ n : ℕ,
      let z := GreenFixedPaint.root (centeredSplitPrimeCellScore L) (u+1) (stop δ u) n
      exp (κ*u)/2 < max z 0 + GreenMeanTree.read (GreenMeanTree.store t) z
  cutoff : ∃ k < top δ u, (k = 0 ∨ ⌊exp u⌋₊/2+1 ≤ k) ∧
    ∀ g : ℕ → ℕ, Reach L κ δ u g →
      exp (κ*u)/8 / log (top δ u) < sample L κ δ u k g
  shortage : ∀ G : ℕ → ℕ → ℕ, Allowed L κ δ u G →
    splitMass L (top δ u) (coverage L κ δ u G) + exp (κ*u)/8 <
      baseline (top δ u) (coverage L κ δ u G)

theorem pressure (hk : 0 < κ) (hk' : κ < 1/2) (hd : 0 < δ) (hu : 2 ≤ u)
    (ht : (2+δ)/δ ≤ u) (hp : Bad L κ δ u) : Pressure L κ δ u := by
  have h0 : 0 ≤ u := by linarith
  exact ⟨GreenFixedMany.count L hk hd h0 hp,GreenFixedMany.mass L hk hd h0 hp,
    fun _ => whole L hk' hd h0 ht,GreenFixedRun.run L hk hk' hd h0 ht hp,
    every_clock L hk hd h0 hp,GreenFixedCommon.common L hk hk' hd hu ht hp,
    fun G hg => lt_of_not_ge fun h =>
      (lower L hk hk' hd hu ht hp G hg).not_ge ((price L G hg).mpr h)⟩

def Persistent : Prop :=
  ∃ κ : ℝ, 0 < κ ∧ κ < 1/2 ∧ ∀ δ > (0:ℝ), ∃ t : ℝ, ∀ u ≥ t, Pressure L κ δ u

theorem persistent_iff : Persistent L ↔ ¬ Plan L := by
  constructor
  · rintro ⟨κ,hk,hk',h⟩ p
    obtain ⟨δ,hd,q⟩ := p κ hk hk'
    obtain ⟨t,ht⟩ := h δ hd
    obtain ⟨u,hu,G,hg,hp⟩ := q t
    exact ((ht u hu).shortage G hg).not_ge hp
  · intro h
    obtain ⟨κ,hk,hk',q⟩ := (GreenFieldVerdict.persistent_iff L).mpr (mt (criterion L).mpr h)
    refine ⟨κ,hk,hk',fun δ hd => ?_⟩
    obtain ⟨t,ht⟩ := eventual_bad L hd q
    refine ⟨t,fun u hu => ?_⟩
    obtain ⟨ha,hb,hp⟩ := ht u hu
    exact pressure L hk hk' hd ha hb hp

theorem failure {K : Type*} [Field K] [NumberField K] (bad : ¬ DedekindZetaRH K) :
    ∃ (M : Type) (_ : Field M) (_ : NumberField M) (_ : IsGalois ℚ M),
      (∃ ζ : M, IsPrimitiveRoot ζ 12) ∧ Nonempty (K₀ →ₐ[ℚ] M) ∧ Persistent M := by
  obtain ⟨M,f,n,g,hz,hi,hp,_⟩ := GreenFieldVerdict.failure bad
  exact ⟨M,f,n,g,hz,hi,(persistent_iff M).mpr
    (mt (criterion M).mp ((GreenFieldVerdict.persistent_iff M).mp hp))⟩

theorem all_fields
    (hd : ∀ (M : Type) [Field M] [NumberField M] [IsGalois ℚ M],
      (∃ ζ : M, IsPrimitiveRoot ζ 12) → (K₀ →ₐ[ℚ] M) → Plan M)
    (K : Type*) [Field K] [NumberField K] : DedekindZetaRH K :=
  GreenFieldPulse.all_fields (fun M _ _ _ hz hi => (criterion M).mp (hd M hz hi)) K

#print axioms criterion
#print axioms signed_iff
#print axioms pressure
#print axioms persistent_iff
#print axioms failure
#print axioms all_fields
end GreenFixedVerdict
