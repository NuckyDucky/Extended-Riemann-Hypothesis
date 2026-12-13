import AbelianFrobenius

namespace FieldTarget
open IsDedekindDomain SuperZetaResearch.Discriminant23SplitMass IsCyclotomicExtension.Rat
open scoped NumberField

/-- The splitting primes of an abelian number field eventually occupy a fixed
set of invertible classes, with the exact cardinality prescribed by the degree. -/
theorem abelian_splitting_residues (K : Type) [Field K] [NumberField K] [IsAbelianGalois ℚ K] :
    ∃ n : ℕ, 0 < n ∧ ∃ S : Finset (ZMod n)ˣ,
      S.card * Module.finrank ℚ K = Nat.totient n ∧
      ∃ M : ℕ, ∀ p ≥ M, p.Prime →
        (rationalPrimeSplitsCompletely K p ↔ ∃ u ∈ S, (u : ZMod n) = (p : ZMod n)) := by
  classical
  obtain ⟨n, hn, ⟨ι⟩⟩ := cyclotomicEmbedding_of_abelian_numberField K
  let : NeZero n := ⟨hn.ne'⟩
  let E := CyclotomicField n ℚ
  let F : IntermediateField ℚ E := ι.fieldRange
  let e : K ≃ₐ[ℚ] F := AlgEquiv.ofBijective ι.rangeRestrict
    ⟨RingHom.injective _, AlgHom.rangeRestrict_surjective _⟩
  let _ : IsCyclotomicExtension {n} ℚ E := CyclotomicField.isCyclotomicExtension n ℚ
  let _ : IsAbelianGalois ℚ E := IsCyclotomicExtension.isAbelianGalois {n} ℚ E
  let g := galEquivZMod n E
  let b : F.fixingSubgroup ↪ (ZMod n)ˣ :=
    ⟨fun σ => g σ.val, fun _ _ h => Subtype.ext (g.injective h)⟩
  let _ : Fintype F.fixingSubgroup := Fintype.ofFinite _
  refine ⟨n, hn, Finset.univ.map b, ?_, n + (NumberField.discr K).natAbs +
    (NumberField.discr E).natAbs + 1, ?_⟩
  · rw [Finset.card_map, Finset.card_univ, ← Nat.card_eq_fintype_card,
      e.toLinearEquiv.finrank_eq, IntermediateField.finrank_eq_fixingSubgroup_index,
      Subgroup.card_mul_index, Nat.card_congr g.toEquiv, Nat.card_eq_fintype_card,
      ZMod.card_units_eq_totient]
  intro p hM hp
  have unram (L : Type) [Field L] [NumberField L] (hd : (NumberField.discr L).natAbs < p) :
      ¬ (p : ℤ) ∣ NumberField.discr L :=
    fun h => hd.not_ge (Nat.le_of_dvd (Int.natAbs_pos.mpr (NumberField.discr_ne_zero L))
      (Int.natCast_dvd.mp h))
  have hK := unram K (by omega)
  have hE := unram E (by omega)
  have hF : ¬ (p : ℤ) ∣ NumberField.discr ↥F := by
    rwa [← NumberField.discr_eq_discr_of_algEquiv K e]
  let J := cutoffRationalPrime hp
  let : J.asIdeal.IsPrime := J.isPrime
  obtain ⟨P⟩ := Ideal.nonempty_primesOver (S := 𝓞 E) J.asIdeal
  let Q : HeightOneSpectrum (𝓞 E) :=
    ⟨P.val, P.property.1, Ideal.ne_bot_of_mem_primesOver J.ne_bot P.property⟩
  have hQ : Q.asIdeal.LiesOver J.asIdeal := P.property.2
  let σ := arithFrobAt (𝓞 ℚ) Gal(E/ℚ) Q.asIdeal
  have hσ : IsArithFrobAt (𝓞 ℚ) σ Q.asIdeal := .arithFrobAt (𝓞 ℚ) Gal(E/ℚ) Q.asIdeal
  have hres : (g σ : ZMod n) = (p : ZMod n) :=
    cyclotomic_arithFrob_residue n E hp (by omega) Q hQ σ hσ
  rw [MinimalCompositum.split_iff_of_equiv K ↥F e hp hK,
    MinimalCompositum.split_iff_frobenius_fixes E F hp hF hE Q hQ]
  constructor
  · intro h
    exact ⟨g σ, Finset.mem_map.mpr ⟨⟨σ, h⟩, Finset.mem_univ _, rfl⟩, hres⟩
  · rintro ⟨u, hu, he⟩
    obtain ⟨τ, _, rfl⟩ := Finset.mem_map.mp hu
    have ht : τ.val = σ := g.injective (Units.ext (he.trans hres.symm))
    change σ ∈ F.fixingSubgroup
    rw [← ht]
    exact τ.property

#print axioms FieldTarget.abelian_splitting_residues
end FieldTarget

