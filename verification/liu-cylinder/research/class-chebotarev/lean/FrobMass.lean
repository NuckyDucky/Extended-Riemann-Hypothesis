import GreenQuatGuardPair

/-!
# The class masses sum to one at unramified primes

`PaintVolumes.neg_complement` (Liu's complement step on cylinder volumes) holds for any family of
class samples summing to a total. To apply it to the actual Frobenius classes we need
Σ_g classMass g p = 1. OpenAI's `classMass g p` sums the place weights of the places over p whose Frobenius
is g, and `Frob v g` asks e(v) = 1 and g•x ≡ x^p mod v.

* `frob_exists`: at every place there is a g with g•x ≡ x^p (Mathlib's
  `IsArithFrobAt.exists_of_isInvariant`); with e = 1 this is OpenAI's `IsFrob`.
* `frob_unique`: two such g differ by an inertia element, and inertia has order e = 1
  (Mathlib's `Ideal.card_inertia_eq_ramificationIdxIn`).
* `sum_mass`: if every place over p has e = 1, then Σ_g classMass g p = 1.

OpenAI marks: `mass`, `IsFrob`, `frobPlaces`, `pPlaces`, `sum_weight_pPlaces`, `FinPlace` (definitions
and one lemma from OAI Primes/Arith). Tensor geometry: none.
-/
noncomputable section
namespace ClassChebotarev.FrobMass
open NumberField
open scoped Classical Pointwise

variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]

local notation "Place" => OAI.NumberTheory.Transcendence.Arith.FinPlace
local notation "Frob" => OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.IsFrob
local notation "classMass" => OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.mass
local notation "places" => OAI.NumberTheory.Transcendence.Arith.pPlaces

theorem card_eq_resPrime (v : Place K) :
    Nat.card (ℤ ⧸ v.asIdeal.under ℤ) = (v.resPrime : ℕ) := by
  show _ = Ideal.absNorm (Ideal.under ℤ v.asIdeal)
  rw [Ideal.absNorm_apply, Submodule.cardQuot_apply]

theorem frob_exists (v : Place K) (he : v.e = 1) : ∃ g : Gal(K/ℚ), Frob v g := by
  have : Finite (𝓞 K ⧸ v.asIdeal) := Ideal.finiteQuotientOfFreeOfNeBot _ v.ne_bot
  obtain ⟨σ, hσ⟩ := IsArithFrobAt.exists_of_isInvariant ℤ Gal(K/ℚ) v.asIdeal
  refine ⟨σ, he, fun x => ?_⟩
  have := hσ x
  rwa [card_eq_resPrime] at this

theorem frob_unique (v : Place K) {g g' : Gal(K/ℚ)} (hg : Frob v g) (hg' : Frob v g') :
    g = g' := by
  have : Finite (𝓞 K ⧸ v.asIdeal) := Ideal.finiteQuotientOfFreeOfNeBot _ v.ne_bot
  have h1 : IsArithFrobAt ℤ g v.asIdeal := fun x => by rw [card_eq_resPrime]; exact hg.2 x
  have h2 : IsArithFrobAt ℤ g' v.asIdeal := fun x => by rw [card_eq_resPrime]; exact hg'.2 x
  have hin := h1.mul_inv_mem_inertia h2
  have hcard : Nat.card (Ideal.inertia Gal(K/ℚ) v.asIdeal) = 1 := by
    rw [Ideal.card_inertia_eq_ramificationIdxIn (v.asIdeal.under ℤ) v.asIdeal,
      Ideal.ramificationIdxIn_eq_ramificationIdx (v.asIdeal.under ℤ) v.asIdeal Gal(K/ℚ)]
    exact hg.1
  have hsub : Subsingleton (Ideal.inertia Gal(K/ℚ) v.asIdeal) :=
    (Nat.card_eq_one_iff_unique.mp hcard).1
  have : (⟨g * g'⁻¹, hin⟩ : Ideal.inertia Gal(K/ℚ) v.asIdeal) = ⟨1, Subgroup.one_mem _⟩ :=
    Subsingleton.elim _ _
  have h3 : g * g'⁻¹ = 1 := congrArg Subtype.val this
  exact mul_inv_eq_one.mp h3

/-- **Class masses sum to one** at a prime all of whose places are unramified. -/
theorem sum_mass (p : Nat.Primes) (hp : ∀ v ∈ places K p, v.e = 1) :
    ∑ g : Gal(K/ℚ), classMass g p = 1 := by
  have hcount : ∀ v ∈ places K p,
      ∑ g : Gal(K/ℚ), (if Frob v g then v.place.weight else 0) = v.place.weight := by
    intro v hv
    obtain ⟨g0, hg0⟩ := frob_exists v (hp v hv)
    rw [Finset.sum_eq_single g0]
    · rw [if_pos hg0]
    · intro g _ hne
      rw [if_neg]
      intro hg
      exact hne (frob_unique v hg hg0)
    · intro h; exact absurd (Finset.mem_univ g0) h
  calc ∑ g : Gal(K/ℚ), classMass g p
      = ∑ g : Gal(K/ℚ), ∑ v ∈ places K p, (if Frob v g then v.place.weight else 0) := by
        refine Finset.sum_congr rfl fun g _ => ?_
        rw [OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.mass,
          OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.frobPlaces, Finset.sum_filter]
    _ = ∑ v ∈ places K p, ∑ g : Gal(K/ℚ), (if Frob v g then v.place.weight else 0) :=
        Finset.sum_comm
    _ = ∑ v ∈ places K p, v.place.weight := Finset.sum_congr rfl hcount
    _ = 1 := OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.sum_weight_pPlaces K p

/-- The class prime weights (as read by `sample`, through g⁻¹) add up to the rational weight
`dLog p = (p−1) log p / p²` at every unramified prime. So the class samples sum to the rational
sample there, which is what `PaintVolumes.neg_complement` needs as its total. -/
theorem sum_primeWeight (p : Nat.Primes) (hp : ∀ v ∈ places K p, v.e = 1) :
    ∑ g : Gal(K/ℚ), OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.primeWeight g⁻¹ p =
      OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.dLog p := by
  simp only [OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.primeWeight]
  have hinv : ∑ g : Gal(K/ℚ), classMass g⁻¹ p = ∑ g : Gal(K/ℚ), classMass g p :=
    Fintype.sum_bijective (·⁻¹) inv_involutive.bijective _ _ (fun _ => rfl)
  rw [← Finset.sum_mul, hinv, sum_mass p hp, one_mul]

/-! ## The spire clock is Liu's residue entropy

The spire projection reads a class through the clock of order `orderOf g`. Liu (§1.1, §10.2)
charges a uniform residue at a place of residue degree f the entropy f·log p and compensates the
excess with a window of log-length (f−1)·log p. At an unramified place the two coincide:
the order of the Frobenius is the residue degree, and the residue field has p^f elements. -/

attribute [local instance] Ideal.Quotient.field in
/-- At an unramified place, the order of the Frobenius equals the residue degree. -/
theorem orderOf_frob (v : Place K) {g : Gal(K/ℚ)} (hg : Frob v g) :
    orderOf g = Module.finrank (ℤ ⧸ v.asIdeal.under ℤ) (𝓞 K ⧸ v.asIdeal) := by
  have hQ : v.asIdeal.IsMaximal := v.isMaximal
  have hP : (v.asIdeal.under ℤ).IsMaximal := inferInstance
  have : Finite (𝓞 K ⧸ v.asIdeal) := Ideal.finiteQuotientOfFreeOfNeBot _ v.ne_bot
  have : Finite (ℤ ⧸ v.asIdeal.under ℤ) := .of_injective _ Ideal.algebraMap_quotient_injective
  letI := Fintype.ofFinite (ℤ ⧸ v.asIdeal.under ℤ)
  have h1 : IsArithFrobAt ℤ g v.asIdeal := fun x => by rw [card_eq_resPrime]; exact hg.2 x
  let s : MulAction.stabilizer Gal(K/ℚ) v.asIdeal := ⟨g, h1.mem_stabilizer⟩
  let φ := Ideal.Quotient.stabilizerHom v.asIdeal (v.asIdeal.under ℤ) Gal(K/ℚ)
  have hφs : φ s = FiniteField.frobeniusAlgEquivOfAlgebraic (ℤ ⧸ v.asIdeal.under ℤ) (𝓞 K ⧸ v.asIdeal) := by
    apply AlgEquiv.ext
    intro y
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
    rw [Ideal.Quotient.stabilizerHom_apply, FiniteField.coe_frobeniusAlgEquivOfAlgebraic]
    show Ideal.Quotient.mk _ (s • x) = (Ideal.Quotient.mk _ x) ^ Fintype.card (ℤ ⧸ v.asIdeal.under ℤ)
    rw [← map_pow, Ideal.Quotient.eq, ← Nat.card_eq_fintype_card]
    exact h1 x
  have hinj : Function.Injective φ := by
    rw [injective_iff_map_eq_one]
    intro a ha
    have hk : a ∈ φ.ker := ha
    rw [Ideal.Quotient.ker_stabilizerHom] at hk
    have hcard : Nat.card (Ideal.inertia Gal(K/ℚ) v.asIdeal) = 1 := by
      rw [Ideal.card_inertia_eq_ramificationIdxIn (v.asIdeal.under ℤ) v.asIdeal,
        Ideal.ramificationIdxIn_eq_ramificationIdx (v.asIdeal.under ℤ) v.asIdeal Gal(K/ℚ)]
      exact hg.1
    have hsub : Subsingleton (Ideal.inertia Gal(K/ℚ) v.asIdeal) :=
      (Nat.card_eq_one_iff_unique.mp hcard).1
    have hmem : (a : Gal(K/ℚ)) ∈ Ideal.inertia Gal(K/ℚ) v.asIdeal := fun x => hk x
    have h4 : (⟨a, hmem⟩ : Ideal.inertia Gal(K/ℚ) v.asIdeal) = ⟨1, Subgroup.one_mem _⟩ :=
      Subsingleton.elim _ _
    have h3 : (a : Gal(K/ℚ)) = 1 := congrArg (fun z : Ideal.inertia Gal(K/ℚ) v.asIdeal => (z : Gal(K/ℚ))) h4
    exact Subtype.ext h3
  calc orderOf g = orderOf s := Subgroup.orderOf_coe s
    _ = orderOf (φ s) := (orderOf_injective φ hinj s).symm
    _ = _ := by rw [hφs, FiniteField.orderOf_frobeniusAlgEquivOfAlgebraic]

attribute [local instance] Ideal.Quotient.field in
/-- **Liu's residue entropy is the spire clock.** At an unramified place, the entropy of a uniform
residue, log #(𝓞K/v), equals (order of the Frobenius) · log p. -/
theorem log_card_residue (v : Place K) {g : Gal(K/ℚ)} (hg : Frob v g) :
    Real.log (Nat.card (𝓞 K ⧸ v.asIdeal)) = orderOf g * Real.log (v.resPrime : ℕ) := by
  have hQ : v.asIdeal.IsMaximal := v.isMaximal
  have hP : (v.asIdeal.under ℤ).IsMaximal := inferInstance
  have : Finite (𝓞 K ⧸ v.asIdeal) := Ideal.finiteQuotientOfFreeOfNeBot _ v.ne_bot
  have : Finite (ℤ ⧸ v.asIdeal.under ℤ) := .of_injective _ Ideal.algebraMap_quotient_injective
  letI := Fintype.ofFinite (ℤ ⧸ v.asIdeal.under ℤ)
  letI := Fintype.ofFinite (𝓞 K ⧸ v.asIdeal)
  rw [orderOf_frob v hg, ← card_eq_resPrime, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    Module.card_eq_pow_finrank (K := ℤ ⧸ v.asIdeal.under ℤ), Nat.cast_pow, Real.log_pow]

/-- The finite prime set read by `GreenQuatGuard.sample` (same term as `PaintExchange.samplePool`). -/
def pool (b m : ℕ) : Finset Nat.Primes :=
  ((Set.finite_Iic ⌊OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Xval b m * (b:ℝ)^2⌋₊).preimage
    Nat.Primes.coe_nat_injective.injOn).toFinset

/-- **The class samples add up to the rational sample.** If every prime whose window contains `u`
is unramified, the sum over all classes of the cap's samples at `u` is the rational short Mertens
sample Σ (p−1) log p/p² over the window, minus h. This is the total that
`PaintVolumes.neg_complement` uses: one class's deficit volume is at most the rational deficit
volume plus the other classes' excess volumes. -/
theorem sum_samples (b m : ℕ) (h u : ℝ)
    (hp : ∀ p ∈ pool b m, Real.log p.val - Real.log (OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Xval b m)
        ∈ Set.Icc (u - h) u → ∀ v ∈ places K p, v.e = 1) :
    ∑ g : Gal(K/ℚ), GreenQuatGuard.sample g b m h u =
      GreenQuatGuard.back (pool b m) OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.dLog
        (fun p => Real.log p.val - Real.log (OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Xval b m)) 0 h u
        - h := by
  have hcard : (Fintype.card Gal(K/ℚ) : ℝ) = Module.finrank ℚ K := by
    rw [← Nat.card_eq_fintype_card]; exact_mod_cast IsGalois.card_aut_eq_finrank ℚ K
  have hd : (Module.finrank ℚ K : ℝ) ≠ 0 := by
    have := Module.finrank_pos (R := ℚ) (M := K); positivity
  simp only [GreenQuatGuard.sample, GreenQuatGuard.back, GreenQuatGuard.box]
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard,
    mul_div_cancel₀ _ hd]
  congr 1
  change ∑ g : Gal(K/ℚ), ∑ p ∈ pool b m, _ = ∑ p ∈ pool b m, _
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p hpool => ?_
  simp only [Set.indicator_apply]
  split_ifs with hmem
  · rw [sum_primeWeight p (hp p hpool ⟨by linarith [hmem.2], by linarith [hmem.1]⟩)]
  · simp

end ClassChebotarev.FrobMass
end

#print axioms ClassChebotarev.FrobMass.frob_exists
#print axioms ClassChebotarev.FrobMass.frob_unique
#print axioms ClassChebotarev.FrobMass.sum_mass
#print axioms ClassChebotarev.FrobMass.sum_primeWeight
#print axioms ClassChebotarev.FrobMass.orderOf_frob
#print axioms ClassChebotarev.FrobMass.log_card_residue
#print axioms ClassChebotarev.FrobMass.sum_samples
