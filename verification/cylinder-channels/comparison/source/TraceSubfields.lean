import AbelianFrobenius

namespace FieldTarget.MinimalCompositum
open IsDedekindDomain IntermediateField SuperZetaResearch.Discriminant23SplitMass
open IsCyclotomicExtension.Rat Filter
open scoped NumberField Classical

noncomputable section

def traceKernel (χ : DirichletCharacter ℂ 12) : Subgroup Gal(↥cyclotomic/ℚ) :=
  (χ.toUnitHom.comp (galEquivZMod 12 ↥cyclotomic).toMonoidHom).ker

def traceFixed (χ : DirichletCharacter ℂ 12) : IntermediateField ℚ ↥cyclotomic :=
  fixedField (traceKernel χ)

instance traceFixedGalois (χ : DirichletCharacter ℂ 12) : IsGalois ℚ ↥(traceFixed χ) := by
  infer_instance

theorem large_unramified (E : Type) [Field E] [NumberField E] :
    ∀ᶠ p : ℕ in atTop, p.Prime → ¬ (p : ℤ) ∣ NumberField.discr E := by
  filter_upwards [eventually_gt_atTop (NumberField.discr E).natAbs] with p hp _ h
  exact hp.not_ge (Nat.le_of_dvd (Int.natAbs_pos.mpr (NumberField.discr_ne_zero E))
    (Int.natCast_dvd.mp h))

theorem traceFixed_split (χ : DirichletCharacter ℂ 12) :
    ∀ᶠ p : ℕ in atTop, p.Prime →
      (rationalPrimeSplitsCompletely ↥(traceFixed χ) p ↔ χ (p : ZMod 12) = 1) := by
  filter_upwards [large_unramified ↥cyclotomic, large_unramified ↥(traceFixed χ),
    eventually_gt_atTop 12] with p he hf h12 hp
  let J := cutoffRationalPrime hp
  let : J.asIdeal.IsPrime := J.isPrime
  obtain ⟨P⟩ := Ideal.nonempty_primesOver (S := 𝓞 ↥cyclotomic) J.asIdeal
  let Q : HeightOneSpectrum (𝓞 ↥cyclotomic) :=
    ⟨P.val, P.property.1, Ideal.ne_bot_of_mem_primesOver J.ne_bot P.property⟩
  have hQ : Q.asIdeal.LiesOver J.asIdeal := P.property.2
  let σ := arithFrobAt (𝓞 ℚ) Gal(↥cyclotomic/ℚ) Q.asIdeal
  have hσ : IsArithFrobAt (𝓞 ℚ) σ Q.asIdeal := .arithFrobAt (𝓞 ℚ) Gal(↥cyclotomic/ℚ) Q.asIdeal
  have hres := cyclotomic_arithFrob_residue 12 ↥cyclotomic hp h12 Q hQ σ hσ
  rw [split_iff_frobenius_fixes ↥cyclotomic (traceFixed χ) hp (hf hp) (he hp) Q hQ,
    traceFixed, fixingSubgroup_fixedField, traceKernel, MonoidHom.mem_ker]
  change χ.toUnitHom (galEquivZMod 12 ↥cyclotomic σ) = 1 ↔ _
  rw [← Units.val_inj, MulChar.coe_toUnitHom, hres, Units.val_one]

variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E]

theorem split_sup_eventually (F G : IntermediateField ℚ E)
    [IsGalois ℚ ↥F] [IsGalois ℚ ↥G] [IsGalois ℚ ↥(F ⊔ G)] :
    ∀ᶠ p : ℕ in atTop, p.Prime →
      (rationalPrimeSplitsCompletely ↥(F ⊔ G) p ↔
       rationalPrimeSplitsCompletely ↥F p ∧ rationalPrimeSplitsCompletely ↥G p) := by
  filter_upwards [large_unramified E, large_unramified ↥F, large_unramified ↥G,
    large_unramified ↥(F ⊔ G)] with p he hf hg hs hp
  let J := cutoffRationalPrime hp
  let : J.asIdeal.IsPrime := J.isPrime
  obtain ⟨P⟩ := Ideal.nonempty_primesOver (S := 𝓞 E) J.asIdeal
  let Q : HeightOneSpectrum (𝓞 E) :=
    ⟨P.val, P.property.1, Ideal.ne_bot_of_mem_primesOver J.ne_bot P.property⟩
  have hQ : Q.asIdeal.LiesOver J.asIdeal := P.property.2
  rw [split_iff_frobenius_fixes E (F ⊔ G) hp (hs hp) (he hp) Q hQ,
    split_iff_frobenius_fixes E F hp (hf hp) (he hp) Q hQ,
    split_iff_frobenius_fixes E G hp (hg hp) (he hp) Q hQ, fixingSubgroup_sup]
  rfl

def tracePart {G : IntermediateField ℚ E} (e : ↥G ≃ₐ[ℚ] ↥cyclotomic)
    (χ : DirichletCharacter ℂ 12) : IntermediateField ℚ E :=
  lift ((traceFixed χ).map e.symm.toAlgHom)

def tracePartEquiv {G : IntermediateField ℚ E} (e : ↥G ≃ₐ[ℚ] ↥cyclotomic)
    (χ : DirichletCharacter ℂ 12) : ↥(traceFixed χ) ≃ₐ[ℚ] ↥(tracePart e χ) :=
  ((traceFixed χ).equivMap e.symm.toAlgHom).trans (liftAlgEquiv _)

instance tracePartGalois {G : IntermediateField ℚ E} (e : ↥G ≃ₐ[ℚ] ↥cyclotomic)
    (χ : DirichletCharacter ℂ 12) : IsGalois ℚ ↥(tracePart e χ) :=
  IsGalois.of_algEquiv (tracePartEquiv e χ)

omit [IsGalois ℚ E] in
theorem tracePart_rank {F G : IntermediateField ℚ E} (e : ↥G ≃ₐ[ℚ] ↥cyclotomic)
    (χ : DirichletCharacter ℂ 12) (hd : F.LinearDisjoint ↥G) :
    Module.finrank ℚ ↥(F ⊔ tracePart e χ) =
      Module.finrank ℚ ↥F * Module.finrank ℚ ↥(traceFixed χ) := by
  have hle : tracePart e χ ≤ G := lift_le _
  rw [(hd.of_le_right hle).finrank_sup, (tracePartEquiv e χ).toLinearEquiv.finrank_eq]

theorem tracePart_split (F : IntermediateField ℚ E) [IsGalois ℚ ↥F]
    {G : IntermediateField ℚ E} (e : ↥G ≃ₐ[ℚ] ↥cyclotomic) (χ : DirichletCharacter ℂ 12) :
    ∀ᶠ p : ℕ in atTop, p.Prime →
      (rationalPrimeSplitsCompletely ↥(F ⊔ tracePart e χ) p ↔
       rationalPrimeSplitsCompletely ↥F p ∧ χ (p : ZMod 12) = 1) := by
  let : IsGalois ℚ ↥(F ⊔ tracePart e χ) :=
    { to_isSeparable := inferInstance, to_normal := inferInstance }
  filter_upwards [split_sup_eventually F (tracePart e χ), traceFixed_split χ,
    large_unramified ↥(traceFixed χ)] with p hs ht hf hp
  rw [hs hp, ← split_iff_of_equiv _ _ (tracePartEquiv e χ) hp (hf hp), ht hp]

end
end FieldTarget.MinimalCompositum

#print axioms FieldTarget.MinimalCompositum.large_unramified
#print axioms FieldTarget.MinimalCompositum.traceFixed_split
#print axioms FieldTarget.MinimalCompositum.split_sup_eventually
#print axioms FieldTarget.MinimalCompositum.tracePart_rank
#print axioms FieldTarget.MinimalCompositum.tracePart_split
