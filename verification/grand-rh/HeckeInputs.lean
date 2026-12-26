import CatalogueMap

/-! Actual Mathlib Hecke characters, including the coefficientwise Euler-product limit.
The elementary residue-field identification below is replayed from the local
L37/liu/src/Lib/TateThesis/LocalAtPlace.lean, sections Residue and NumberField.
Only CatalogueMap and its dependencies are imported. -/
noncomputable section
open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField
namespace GrandRH.HeckeInputs
section Residue

variable {R : Type*} [CommRing R] [IsDedekindDomain R] {K : Type*} [Field K] [Algebra R K]
  [IsFractionRing R K] (v : HeightOneSpectrum R)

theorem algebraMap_mem_maximalIdeal_adicCompletionIntegers_iff (r : R) :
    algebraMap R (v.adicCompletionIntegers K) r ∈
        IsLocalRing.maximalIdeal (v.adicCompletionIntegers K) ↔ r ∈ v.asIdeal := by
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
    adicCompletionIntegers.isUnit_iff_valued_eq_one, algebraMap_adicCompletionIntegers_apply,
    valuedAdicCompletion_eq_valuation', valuation_eq_one_iff_notMem, not_not]

theorem exists_algebraMap_sub_mem_maximalIdeal (x : v.adicCompletionIntegers K) :
    ∃ r : R, x - algebraMap R (v.adicCompletionIntegers K) r ∈
      IsLocalRing.maximalIdeal (v.adicCompletionIntegers K) := by

  have hnhds : {y : v.adicCompletion K | Valued.v (y - (x : v.adicCompletion K)) < 1} ∈
      nhds (x : v.adicCompletion K) :=
    Valued.mem_nhds.2 ⟨1, fun y hy ↦ by
      simpa [Valuation.restrict_lt_one_iff] using hy⟩
  obtain ⟨k, hk⟩ := (denseRange_algebraMap (K := K) v).mem_nhds hnhds
  have hk' : Valued.v ((x : v.adicCompletion K) - (k : v.adicCompletion K)) < 1 := by
    rw [Valuation.map_sub_swap]; exact hk

  have hk1 : v.valuation K k ≤ 1 := by
    rw [← valuedAdicCompletion_eq_valuation']
    have : (k : v.adicCompletion K) = (x : v.adicCompletion K) -
        ((x : v.adicCompletion K) - (k : v.adicCompletion K)) := by ring
    rw [this]
    exact (Valuation.map_sub _ _ _).trans (max_le x.2 hk'.le)
  obtain ⟨r, hr⟩ := exists_valuation_sub_lt_of_integer v hk1 1
  refine ⟨r, ?_⟩
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
    adicCompletionIntegers.isUnit_iff_valued_eq_one]
  refine ne_of_lt ?_
  have hr' : Valued.v (algebraMap K (v.adicCompletion K) (k - algebraMap R K r)) < 1 := by
    rw [Valuation.map_sub_swap] at hr
    have := valuedAdicCompletion_eq_valuation' (R := R) v (k - algebraMap R K r)
    exact this.trans_lt (by simpa using hr)
  have : ((x - algebraMap R (v.adicCompletionIntegers K) r : v.adicCompletionIntegers K) :
      v.adicCompletion K) = ((x : v.adicCompletion K) - (k : v.adicCompletion K)) +
        algebraMap K (v.adicCompletion K) (k - algebraMap R K r) := by
    rw [map_sub]
    simp [algebraMap_adicCompletion]
  rw [this]
  exact Valuation.map_add_lt _ hk' hr'

noncomputable def toResidueFieldAdicCompletionIntegers :
    R →+* IsLocalRing.ResidueField (v.adicCompletionIntegers K) :=
  (IsLocalRing.residue _).comp (algebraMap R (v.adicCompletionIntegers K))

theorem ker_toResidueFieldAdicCompletionIntegers :
    RingHom.ker (toResidueFieldAdicCompletionIntegers (K := K) v) = v.asIdeal := by
  ext r
  rw [RingHom.mem_ker, toResidueFieldAdicCompletionIntegers, RingHom.comp_apply,
    IsLocalRing.residue_eq_zero_iff, algebraMap_mem_maximalIdeal_adicCompletionIntegers_iff]

theorem toResidueFieldAdicCompletionIntegers_surjective :
    Function.Surjective (toResidueFieldAdicCompletionIntegers (K := K) v) := by
  intro y
  obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective y
  obtain ⟨r, hr⟩ := exists_algebraMap_sub_mem_maximalIdeal v x
  exact ⟨r, (Ideal.Quotient.eq.2 hr).symm⟩

noncomputable def residueFieldEquiv :
    (R ⧸ v.asIdeal) ≃+* IsLocalRing.ResidueField (v.adicCompletionIntegers K) :=
  (Ideal.quotEquivOfEq (ker_toResidueFieldAdicCompletionIntegers v).symm).trans
    (RingHom.quotientKerEquivOfSurjective (toResidueFieldAdicCompletionIntegers_surjective v))

end Residue

section NumberField

variable {K : Type*} [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K))

instance : Finite (IsLocalRing.ResidueField (v.adicCompletionIntegers K)) :=
  haveI := Ideal.finiteQuotientOfFreeOfNeBot v.asIdeal v.ne_bot
  Finite.of_equiv _ (residueFieldEquiv v).toEquiv

theorem natCard_residueField_adicCompletionIntegers :
    Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers K)) =
      Ideal.absNorm v.asIdeal := by
  rw [Ideal.absNorm_apply, Submodule.cardQuot_apply]
  exact (Nat.card_congr (residueFieldEquiv v).toEquiv).symm

end NumberField

open ArithmeticFunction Filter
variable {K : Type*} [Field K] [NumberField K] (χ : HeckeCharacter (𝓞 K) K)

theorem local_mult (v : HeightOneSpectrum (𝓞 K)) :
    (χ.localEulerFactor v).IsMultiplicative := by
  apply isMultiplicative_ofPowerSeries_of_isPrimePow
  · let _ := Fintype.ofFinite (IsLocalRing.ResidueField (v.adicCompletionIntegers K))
    rw [Nat.card_eq_fintype_card]
    exact FiniteField.isPrimePow_card _
  · simp [HeckeCharacter.localPowerSeries]

theorem global_mult : χ.LFunction.IsMultiplicative :=
  isMultiplicative_eulerProduct _ (local_mult χ)

theorem stable (n : ℕ) :
    ∀ᶠ s : Finset (HeightOneSpectrum (𝓞 K)) in atTop,
      (∏ v ∈ s, χ.localEulerFactor v) n = χ.LFunction n := by
  let q := fun v : HeightOneSpectrum (𝓞 K) =>
    Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers K))
  have : Northcott q := by
    have h : q = fun v => v.asIdeal.absNorm := funext natCard_residueField_adicCompletionIntegers
    rw [h]
    infer_instance
  exact tendsTo_eulerProduct_ofPowerSeries q χ.localPowerSeries
    (fun _ => by simp [HeckeCharacter.localPowerSeries]) n

open PrimeSupport

def input : PrimeSupport.Multiplicative := ⟨χ.LFunction, global_mult χ⟩

def slots : Cylinder := coordinates (input χ)

def partialInput (s : Finset (HeightOneSpectrum (𝓞 K))) : PrimeSupport.Multiplicative :=
  ⟨∏ v ∈ s, χ.localEulerFactor v,
    isMultiplicative_finsetProd _ _ (fun v _ => local_mult χ v)⟩

/-- One finite set of places suffices simultaneously for every coefficient and
every cylinder entry through n. Any finite enlargement also suffices. -/
theorem stable_prefix (n : ℕ) :
    ∀ᶠ s : Finset (HeightOneSpectrum (𝓞 K)) in atTop,
      (∀ i ≤ n, (partialInput χ s).val i = χ.LFunction i) ∧
      (∀ p : Nat.Primes, ∀ r : ℕ, p.val^(r+1) ≤ n →
        coordinates (partialInput χ s) (p,r) = slots χ (p,r)) := by
  have h : ∀ᶠ s : Finset (HeightOneSpectrum (𝓞 K)) in atTop,
      ∀ i ∈ Finset.Iic n, (partialInput χ s).val i = χ.LFunction i :=
    (eventually_all_finset _).2 fun i _ => stable χ i
  filter_upwards [h] with s hs
  simp only [Finset.mem_Iic] at hs
  exact ⟨hs, (prefix_iff (partialInput χ s) (input χ) n).mp hs⟩

theorem recover (n : ℕ) : (coordinates.symm (slots χ)).val n = χ.LFunction n := by
  rw [slots, Equiv.symm_apply_apply]
  rfl

theorem finite_recovery (x : Cylinder) (n : ℕ)
    (h : ∀ p : Nat.Primes, ∀ r : ℕ, p.val^(r+1) ≤ n → x (p,r) = slots χ (p,r)) :
    (coordinates.symm x).val n = χ.LFunction n :=
  (inverse_prefix x (slots χ) n h).trans (recover χ n)

theorem recover_series (s : ℂ) :
    LSeries (coordinates.symm (slots χ)).val s = χ.LSeries s := by
  rw [slots, Equiv.symm_apply_apply]
  rfl

#print axioms local_mult
#print axioms global_mult
#print axioms stable
#print axioms stable_prefix
#print axioms finite_recovery
#print axioms recover_series
end GrandRH.HeckeInputs
