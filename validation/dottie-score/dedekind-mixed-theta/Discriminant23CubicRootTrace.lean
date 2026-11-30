import Discriminant23FactorialTwoCutoff

/-! The standard character of the discriminant-23 sextic is read directly
from the number of roots of the cubic over the rational residue field. -/

namespace SuperZetaResearch.Discriminant23SplitMass

open FieldTarget Finset IsDedekindDomain NumberField Polynomial
open scoped NumberField Classical
open private cubic cubic_map cubic_monic cubic_separable cubic_integral_splits
  eq_one_of_fixes_integral_cubic_roots smul_mem_integral_cubic_roots from Discriminant23FactorialSplitMask
open private inertiaDegIn_rat_eq sexticSplit_iff_inertiaDegIn from Discriminant23FactorialTwoCutoff
open private galois_unramified_prime_count from DedekindGaloisSplitCells
open private perm_cube_eq_one_iff_sign from S3QuadraticSign

noncomputable section

local notation "F23" => (discriminant23QuadraticSubfield : Type)
local notation "L23" => Discriminant23GaloisField

/-- The number of distinct roots modulo the rational prime. -/
def discriminant23CubicRootCount (p : ℕ) : ℕ :=
  if hp : p.Prime then
    letI : Fact p.Prime := ⟨hp⟩
    (cubic (ZMod p)).roots.toFinset.card
  else 0

private abbrev IntegralRoots := ↥(cubic (𝓞 L23)).roots.toFinset

local instance : MulAction Gal(L23/ℚ) IntegralRoots where
  smul σ r := ⟨σ • r.val, Multiset.mem_toFinset.mpr
    (smul_mem_integral_cubic_roots σ (Multiset.mem_toFinset.mp r.property))⟩
  one_smul r := Subtype.ext (one_smul _ r.val)
  mul_smul σ τ r := Subtype.ext (mul_smul σ τ r.val)

private theorem roots_fixed_of_frob_card {p : ℕ} (hp : p.Prime) (h23 : p ≠ 23)
    (P : HeightOneSpectrum (𝓞 L23)) (hOver : P.asIdeal.LiesOver (cutoffRationalPrime hp).asIdeal) :
    let σ := discriminant23RationalFrobenius P
    (Fintype.card IntegralRoots = 3) ∧
      Nat.card {r : IntegralRoots // σ • r = r} = discriminant23CubicRootCount p := by
  let : P.asIdeal.LiesOver (cutoffRationalPrime hp).asIdeal := hOver
  let : P.asIdeal.IsMaximal := P.isMaximal
  let R := (𝓞 L23) ⧸ P.asIdeal
  let : Field R := Ideal.Quotient.field _
  let mk : 𝓞 L23 →+* R := Ideal.Quotient.mk P.asIdeal
  have hp0 : (p : R) = 0 := by
    rw [← map_natCast mk, Ideal.Quotient.eq_zero_iff_mem]
    exact (Ideal.mem_of_liesOver P.asIdeal (cutoffRationalPrime hp).asIdeal (p : 𝓞 ℚ)).mp
      (Ideal.subset_span (Set.mem_singleton _))
  let : CharP R p := (CharP.charP_iff_prime_eq_zero hp).mpr hp0
  let : Fact p.Prime := ⟨hp⟩
  let : Fact (Nat.Prime 23) := ⟨by decide +kernel⟩
  let z := ZMod.castHom (dvd_refl p) R
  have h23R : (23 : R) ≠ 0 := by
    rw [← map_ofNat z]
    intro hz
    exact ZMod.prime_ne_zero p 23 h23 (z.injective (hz.trans (map_zero z).symm))
  have hMap := cubic_integral_splits.roots_map_of_ne_zero (φ := mk) (by
    rw [cubic_map]
    exact (cubic_monic R).ne_zero)
  rw [cubic_map] at hMap
  have hNodup : ((cubic (𝓞 L23)).roots.map mk).Nodup := hMap ▸ nodup_roots (cubic_separable R h23R)
  have hInj := Multiset.inj_on_of_nodup_map hNodup
  have hNatDegree : (cubic (𝓞 L23)).natDegree = 3 := by
    unfold cubic
    have h₁ : ((X : (𝓞 L23)[X]) ^ 3 - X).natDegree = 3 := by
      rw [natDegree_sub_eq_left_of_natDegree_lt (by simp), natDegree_X_pow]
    rw [natDegree_sub_eq_left_of_natDegree_lt (by simp [h₁]), h₁]
  have hCard : Fintype.card IntegralRoots = 3 := by
    rw [Fintype.card_coe, Multiset.toFinset_card_of_nodup hNodup.of_map,
      ← cubic_integral_splits.natDegree_eq_card_roots, hNatDegree]
  let σ := discriminant23RationalFrobenius P
  have hFrob (r : 𝓞 L23) : mk (σ • r) = (mk r) ^ p := by
    have h := (discriminant23RationalFrobenius_isArith P).mk_apply r
    rw [← hOver.over, ← Submodule.cardQuot_apply, ← Ideal.absNorm_apply] at h
    change mk (σ • r) = (mk r) ^ (Ideal.span {(p : 𝓞 ℚ)}).absNorm at h
    rwa [cutoffRationalSpan_absNorm] at h
  have hRange (x : R) : x ∈ z.range ↔ x ^ p = x := by
    change x ∈ (ZMod.castHom (dvd_refl p) R).fieldRange ↔ _
    rw [ZMod.fieldRange_castHom_eq_bot]
    exact Subfield.mem_bot_iff_pow_eq_self R p
  have hRoot (x : ZMod p) : x ∈ (cubic (ZMod p)).roots ↔ z x ∈ (cubic R).roots := by
    rw [mem_roots (cubic_monic _).ne_zero, mem_roots (cubic_monic _).ne_zero, ← cubic_map z,
      IsRoot.def, IsRoot.def, eval_map, eval₂_at_apply, map_eq_zero_iff _ z.injective]
  let B := ↥(cubic (ZMod p)).roots.toFinset
  have hLift (r : {r : IntegralRoots // σ • r = r}) : ∃ x : ZMod p, z x = mk r.val.val := by
    have he : σ • r.val.val = r.val.val := congrArg Subtype.val r.property
    exact (hRange _).mpr (by simpa only [he] using (hFrob r.val.val).symm)
  let f (r : {r : IntegralRoots // σ • r = r}) : B :=
    ⟨(hLift r).choose, Multiset.mem_toFinset.mpr ((hRoot _).mpr (by
      rw [(hLift r).choose_spec, hMap]
      exact Multiset.mem_map.mpr ⟨r.val.val, Multiset.mem_toFinset.mp r.val.property, rfl⟩))⟩
  have hf : ∀ r, z (f r).val = mk r.val.val := fun r ↦ (hLift r).choose_spec
  have hBi : Function.Bijective f := by
    constructor
    · intro r s h
      apply Subtype.ext
      apply Subtype.ext
      apply hInj _ (Multiset.mem_toFinset.mp r.val.property) _ (Multiset.mem_toFinset.mp s.val.property)
      rw [← hf r, ← hf s, h]
    · intro x
      have hx := (hRoot x.val).mp (Multiset.mem_toFinset.mp x.property)
      rw [hMap] at hx
      obtain ⟨r, hr, hxr⟩ := Multiset.mem_map.mp hx
      let r' : IntegralRoots := ⟨r, Multiset.mem_toFinset.mpr hr⟩
      have hFix : σ • r' = r' := by
        apply Subtype.ext
        change σ • r = r
        apply hInj _ (smul_mem_integral_cubic_roots σ hr) _ hr
        rw [hFrob, hxr]
        exact (hRange (z x.val)).mp ⟨x.val, rfl⟩
      refine ⟨⟨r', hFix⟩, Subtype.ext (z.injective ?_)⟩
      exact (hf ⟨r', hFix⟩).trans hxr
  refine ⟨hCard, (Nat.card_congr (Equiv.ofBijective f hBi)).trans ?_⟩
  rw [discriminant23CubicRootCount, dite_eq_left hp, Nat.card_eq_fintype_card, Fintype.card_coe]

private theorem root_count_of_fixed_perm (g : Equiv.Perm (Fin 3)) :
    (Nat.card {i : Fin 3 // g i = i} : ℤ) =
      1 + 3 * (if g = 1 then 1 else 0) - (if g ^ 3 = 1 then 1 else 0) := by
  have h : ∀ g : Equiv.Perm (Fin 3),
      (Fintype.card {i : Fin 3 // g i = i} : ℤ) =
        1 + 3 * (if g = 1 then 1 else 0) - (if g ^ 3 = 1 then 1 else 0) := by decide +kernel
  rw [Nat.card_eq_fintype_card]
  exact h g

private theorem frobenius_cubic_fixed_count (σ : Gal(L23/ℚ)) (hCard : Fintype.card IntegralRoots = 3) :
    (Nat.card {r : IntegralRoots // σ • r = r} : ℤ) =
      1 + 3 * (if σ = 1 then 1 else 0) -
        (if σ ∈ discriminant23QuadraticSubfield.fixingSubgroup then 1 else 0) := by
  let e := Fintype.equivFinOfCardEq hCard
  let φ := e.permCongrHom.toMonoidHom.comp (MulAction.toPermHom Gal(L23/ℚ) IntegralRoots)
  have hOne : ∀ τ : Gal(L23/ℚ), φ τ = 1 ↔ τ = 1 := by
    intro τ
    constructor
    · intro h
      apply eq_one_of_fixes_integral_cubic_roots τ
      intro r hr
      let r' : IntegralRoots := ⟨r, Multiset.mem_toFinset.mpr hr⟩
      have hEval := DFunLike.congr_fun h (e r')
      have hFixed : e (τ • r') = e r' := by simpa [φ, Equiv.permCongrHom, Equiv.permCongr] using hEval
      exact congrArg Subtype.val (e.injective hFixed)
    · rintro rfl
      exact map_one φ
  have hCube : φ σ ^ 3 = 1 ↔ σ ∈ discriminant23QuadraticSubfield.fixingSubgroup := by
    rw [← map_pow, hOne, ← discriminant23_sign_eq_one_iff_fixes_quadratic,
      discriminant23PermutationSign]
    have h := perm_cube_eq_one_iff_sign (discriminant23GaloisPermutation σ)
    rw [← map_pow, ← map_one discriminant23GaloisPermutation,
      discriminant23GaloisPermutation.injective.eq_iff] at h
    exact h.trans (by rw [Units.ext_iff]; rfl)
  have hE (r : IntegralRoots) : σ • r = r ↔ φ σ (e r) = e r := by
    have hApply : φ σ (e r) = e (σ • r) := by
      simp [φ, Equiv.permCongrHom, Equiv.permCongr]
    rw [hApply, e.injective.eq_iff]
  rw [Nat.card_congr (Equiv.subtypeEquiv (q := fun i : Fin 3 ↦ φ σ i = i) e hE),
    root_count_of_fixed_perm]
  simp only [hOne σ, hCube]

private theorem discriminant23_not_dvd_discr {p : ℕ} (hp : p.Prime) (h23 : p ≠ 23) :
    (¬ (p : ℤ) ∣ discr F23) ∧ (¬ (p : ℤ) ∣ discr L23) := by
  have hp23 : ¬ p ∣ 23 := fun h ↦ h23 ((Nat.prime_dvd_prime_iff_eq hp (by decide +kernel)).mp h)
  constructor
  · intro h
    have hAbs := Int.natAbs_dvd_natAbs.mpr h
    rw [Int.natAbs_natCast, discriminant23_quadratic_discriminant] at hAbs
    exact hp23 (by simpa using hAbs)
  · intro h
    have hAbs := Int.natAbs_dvd_natAbs.mpr h
    rw [Int.natAbs_natCast, discriminant23_galois_discriminant_abs] at hAbs
    exact hp23 (hp.dvd_of_dvd_pow hAbs)

/-- The cubic roots simultaneously read both splitting indicators, also
giving one root at the primes inert in the quadratic field. -/
theorem discriminant23CubicRootCount_eq_split_indicators {p : ℕ} (hp : p.Prime) (h23 : p ≠ 23) :
    (discriminant23CubicRootCount p : ℤ) =
      1 + 3 * (if rationalPrimeSplitsCompletely L23 p then 1 else 0) -
        (if rationalPrimeSplitsCompletely F23 p then 1 else 0) := by
  let : Algebra.IsQuadraticExtension ℚ F23 := ⟨discriminant23QuadraticSubfield_finrank⟩
  let q := cutoffRationalPrime hp
  have hNorm : q.asIdeal.absNorm = p := cutoffRationalSpan_absNorm p
  let : q.asIdeal.IsMaximal := q.isMaximal
  obtain ⟨Q₀⟩ := Ideal.nonempty_primesOver (R := 𝓞 ℚ) (S := 𝓞 F23) q.asIdeal
  let Q : HeightOneSpectrum (𝓞 F23) :=
    ⟨Q₀.val, Q₀.property.1, Ideal.ne_bot_of_mem_primesOver q.ne_bot Q₀.property⟩
  let hQ : Q.asIdeal.LiesOver q.asIdeal := Q₀.property.2
  let : Q.asIdeal.LiesOver q.asIdeal := hQ
  let : Q.asIdeal.IsMaximal := Q.isMaximal
  obtain ⟨P₀⟩ := Ideal.nonempty_primesOver (R := 𝓞 F23) (S := 𝓞 L23) Q.asIdeal
  let P : HeightOneSpectrum (𝓞 L23) :=
    ⟨P₀.val, P₀.property.1, Ideal.ne_bot_of_mem_primesOver Q.ne_bot P₀.property⟩
  let hP : P.asIdeal.LiesOver Q.asIdeal := P₀.property.2
  let : P.asIdeal.LiesOver Q.asIdeal := hP
  let hOver : P.asIdeal.LiesOver q.asIdeal := Ideal.LiesOver.trans _ Q.asIdeal _
  let : P.asIdeal.LiesOver q.asIdeal := hOver
  let σ := discriminant23RationalFrobenius P
  have hσ := discriminant23RationalFrobenius_isArith P
  have ⟨hc, hRoots⟩ := roots_fixed_of_frob_card hp h23 P hOver
  have hDisc := discriminant23_not_dvd_discr hp h23
  have hOrder := orderOf_isArithFrobAt_eq_inertiaDeg q P hOver
    (discriminant23_galois_unramified_at_rat_prime q (hNorm.trans_ne h23) P hOver) σ hσ
  have hTop : σ = 1 ↔ rationalPrimeSplitsCompletely L23 p := by
    rw [sexticSplit_iff_inertiaDegIn hp hDisc.2, ← orderOf_eq_one_iff, hOrder]
    change _ ↔ q.asIdeal.inertiaDegIn (𝓞 L23) = 1
    rw [Ideal.inertiaDegIn_eq_inertiaDeg q.asIdeal P.asIdeal Gal(L23/ℚ)]
  have hBot : σ ∈ discriminant23QuadraticSubfield.fixingSubgroup ↔ rationalPrimeSplitsCompletely F23 p := by
    have hFix := discriminant23_frobenius_pow_fixes_quadratic_iff q (hNorm.trans_ne h23) Q P hQ hP σ hσ 1
    simp only [pow_one, Nat.dvd_one] at hFix
    let I : Ideal ℤ := Ideal.span {(p : ℤ)}
    have hCount := galois_unramified_prime_count F23 hp hDisc.1
    have hf : I.inertiaDegIn (𝓞 F23) = Q.asIdeal.inertiaDeg (𝓞 ℚ) := by
      rw [← inertiaDegIn_rat_eq F23 hp]
      exact Ideal.inertiaDegIn_eq_inertiaDeg q.asIdeal Q.asIdeal Gal(F23/ℚ)
    rw [hFix, ← hf]
    change I.inertiaDegIn (𝓞 F23) = 1 ↔ _
    change (I.primesOver (𝓞 F23)).ncard * I.inertiaDegIn (𝓞 F23) = Module.finrank ℚ F23 at hCount
    constructor
    · intro h
      exact (mul_one _).symm.trans (h ▸ hCount)
    · intro h
      change (I.primesOver (𝓞 F23)).ncard = Module.finrank ℚ F23 at h
      rw [h] at hCount
      exact Nat.eq_of_mul_eq_mul_left Module.finrank_pos (hCount.trans (mul_one _).symm)
  rw [← hRoots, frobenius_cubic_fixed_count σ hc, hTop, hBot]

theorem discriminant23_relativeGoodPrimeScore_eq_cubic_roots {p : ℕ} (hp : p.Prime) (h23 : p ≠ 23) :
    relativeGoodPrimeScore F23 L23 p =
      2 * (1 - (discriminant23CubicRootCount p : ℝ)) * Real.log p := by
  let : Algebra.IsQuadraticExtension ℚ F23 := ⟨discriminant23QuadraticSubfield_finrank⟩
  have hDisc := discriminant23_not_dvd_discr hp h23
  rw [relativeGoodPrimeScore, ite_eq_left ⟨hp, hDisc⟩,
    relativeDedekindPrimeScore_of_splitTower F23 L23 hp hDisc.1 hDisc.2,
    discriminant23_galois_field_finrank, discriminant23QuadraticSubfield_finrank]
  have hRoots := discriminant23CubicRootCount_eq_split_indicators hp h23
  by_cases hTop : rationalPrimeSplitsCompletely L23 p
  · have hBase := rationalPrimeSplitsCompletely_of_tower F23 L23 hp hDisc.1 hDisc.2 hTop
    simp only [hBase, hTop, ite_true] at hRoots ⊢
    norm_num at hRoots
    have hR : (discriminant23CubicRootCount p : ℝ) = 3 := by exact_mod_cast hRoots
    rw [hR]
    ring
  · by_cases hBase : rationalPrimeSplitsCompletely F23 p
    · simp only [hBase, hTop, ite_true, ite_false] at hRoots ⊢
      norm_num at hRoots
      have hR : (discriminant23CubicRootCount p : ℝ) = 0 := by exact_mod_cast hRoots
      rw [hR]
      ring
    · simp only [hBase, hTop, ite_false] at hRoots ⊢
      norm_num at hRoots
      have hR : (discriminant23CubicRootCount p : ℝ) = 1 := by exact_mod_cast hRoots
      rw [hR]
      ring

#print axioms discriminant23CubicRootCount_eq_split_indicators
#print axioms discriminant23_relativeGoodPrimeScore_eq_cubic_roots

end
end SuperZetaResearch.Discriminant23SplitMass
