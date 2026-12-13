import MinimalCompositumSplitting
import DedekindAbelianFields
import Mathlib.NumberTheory.NumberField.Cyclotomic.Galois

namespace FieldTarget
open IsDedekindDomain SuperZetaResearch.Discriminant23SplitMass IsCyclotomicExtension.Rat
open scoped NumberField

theorem cyclotomic_arithFrob_residue (n : ℕ) [NeZero n] (E : Type) [Field E]
    [NumberField E] [IsGalois ℚ E] [IsCyclotomicExtension {n} ℚ E]
    {p : ℕ} (hp : p.Prime) (hn : n < p)
    (P : HeightOneSpectrum (𝓞 E)) (hP : P.asIdeal.LiesOver (cutoffRationalPrime hp).asIdeal)
    (σ : Gal(E/ℚ)) (hσ : IsArithFrobAt (𝓞 ℚ) σ P.asIdeal) :
    (galEquivZMod n E σ : ZMod n) = (p : ZMod n) := by
  let : P.asIdeal.IsMaximal := P.isMaximal
  let : P.asIdeal.LiesOver (cutoffRationalPrime hp).asIdeal := hP
  let R := (𝓞 E) ⧸ P.asIdeal
  let : Field R := Ideal.Quotient.field _
  let mk : 𝓞 E →+* R := Ideal.Quotient.mk P.asIdeal
  have hp0 : (p : R) = 0 := by
    rw [← map_natCast mk, Ideal.Quotient.eq_zero_iff_mem]
    simpa only [map_natCast] using
      (Ideal.mem_of_liesOver P.asIdeal (cutoffRationalPrime hp).asIdeal (p : 𝓞 ℚ)).mp
        (Ideal.subset_span (Set.mem_singleton _))
  let : CharP R p := (CharP.charP_iff_prime_eq_zero hp).mpr hp0
  have hnm : (n : 𝓞 E) ∉ P.asIdeal := by
    intro h
    have hz : (n : R) = 0 := by
      rw [← map_natCast mk, Ideal.Quotient.eq_zero_iff_mem]
      exact h
    exact (Nat.not_dvd_of_pos_of_lt (NeZero.pos n) hn) ((CharP.cast_eq_zero_iff R p n).mp hz)
  have hζ := (IsCyclotomicExtension.zeta_spec n ℚ E).toInteger_isPrimitiveRoot
  have h := hσ.apply_of_pow_eq_one hζ.pow_eq_one hnm
  rw [← hP.over, ← Submodule.cardQuot_apply, ← Ideal.absNorm_apply] at h
  change σ • (IsCyclotomicExtension.zeta_spec n ℚ E).toInteger = (IsCyclotomicExtension.zeta_spec n ℚ E).toInteger ^ (Ideal.span {(p : 𝓞 ℚ)}).absNorm at h
  rwa [cutoffRationalSpan_absNorm, galEquivZMod_smul_of_pow_eq n E σ hζ.pow_eq_one,
    (hζ.isOfFinOrder (NeZero.ne _)).pow_inj_mod, ← hζ.eq_orderOf,
    ← ZMod.natCast_eq_natCast_iff', ZMod.natCast_zmod_val] at h

#print axioms FieldTarget.cyclotomic_arithFrob_residue
end FieldTarget


