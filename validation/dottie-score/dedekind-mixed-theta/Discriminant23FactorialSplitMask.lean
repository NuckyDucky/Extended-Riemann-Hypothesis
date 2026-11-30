import Discriminant23RationalFrobenius
import Mathlib.RingTheory.Polynomial.Content

/-! In the discriminant-23 sextic, the content of one integer polynomial
remainder detects complete splitting at all good primes up to its length. -/

namespace SuperZetaResearch.Discriminant23SplitMass

open FieldTarget Finset IsDedekindDomain NumberField Polynomial
open scoped NumberField

noncomputable section

local notation "L23" => Discriminant23GaloisField

theorem cutoffRationalSpan_absNorm (n : ℕ) :
    (Ideal.span {(n : 𝓞 ℚ)}).absNorm = n := by
  rw [Ideal.absNorm_span_natCast, RingOfIntegers.rank, Module.finrank_self, pow_one]

def cutoffRationalPrime {n : ℕ} (hn : n.Prime) : HeightOneSpectrum (𝓞 ℚ) :=
  ⟨Ideal.span {(n : 𝓞 ℚ)}, Ideal.isPrime_of_irreducible_absNorm
    (by simpa only [cutoffRationalSpan_absNorm] using (Nat.prime_iff.mp hn).irreducible),
    fun h ↦ hn.ne_zero (by simpa only [h, Ideal.absNorm_bot] using (cutoffRationalSpan_absNorm n).symm)⟩

private def cubic (R : Type*) [CommRing R] : R[X] := X ^ 3 - X - 1

private theorem cubic_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) :
    (cubic R).map f = cubic S := by simp [cubic]

private theorem cubic_monic (R : Type*) [CommRing R] [Nontrivial R] : (cubic R).Monic := by
  have h₁ : ((X : R[X]) ^ 3 - X).Monic := (monic_X.pow _).sub_of_left (by simp)
  have h₂ : ((X : R[X]) ^ 3 - X).degree = 3 := by
    rw [degree_sub_eq_left_of_degree_lt (by simp), degree_X_pow]
    norm_num
  exact h₁.sub_of_left (by simp [h₂])

private theorem cubic_separable (R : Type*) [Field R] (h23 : (23 : R) ≠ 0) :
    (cubic R).Separable := by
  let A : R[X] := C (18 : R) * X - C (27 : R)
  let B : R[X] := C (4 : R) - C (6 : R) * X ^ 2 + C (9 : R) * X
  have hd : (cubic R).derivative = C (3 : R) * X ^ 2 - 1 := by
    unfold cubic
    rw [derivative_sub, derivative_sub, derivative_one, derivative_X, derivative_X_pow, sub_zero]
    rfl
  have hBezout : A * cubic R + B * (cubic R).derivative = C (23 : R) := by
    rw [hd]
    simp only [A, B, cubic, map_ofNat]
    ring
  refine ⟨C ((23 : R)⁻¹) * A, C ((23 : R)⁻¹) * B, ?_⟩
  rw [mul_assoc, mul_assoc, ← mul_add, hBezout, ← map_mul, inv_mul_cancel₀ h23, map_one]

private theorem cubic_integral_splits : (cubic (𝓞 L23)).Splits := by
  let i := algebraMap (𝓞 L23) L23
  refine Splits.of_splits_map_of_injective (i := i) RingOfIntegers.coe_injective ?_ ?_
  · simpa only [cubic_map, show discriminant23Cubic = cubic ℚ by rfl] using
      (Polynomial.IsSplittingField.splits L23 discriminant23Cubic)
  · intro x hx
    rw [cubic_map] at hx
    have hx' := (mem_roots (cubic_monic L23).ne_zero).mp hx
    refine ⟨⟨x, ⟨cubic ℤ, cubic_monic ℤ, ?_⟩⟩, rfl⟩
    change aeval x (cubic ℤ) = 0
    rwa [← eval_map_algebraMap, cubic_map]

private theorem eq_one_of_fixes_integral_cubic_roots
    (σ : Gal(L23/ℚ)) (hFix : ∀ r ∈ (cubic (𝓞 L23)).roots, σ • r = r) : σ = 1 := by
  let i := algebraMap (𝓞 L23) L23
  apply AlgEquiv.coe_toAlgHom_injective
  apply AlgHom.ext_of_adjoin_eq_top (Polynomial.IsSplittingField.adjoin_rootSet L23 discriminant23Cubic)
  intro x hx
  have hxEval := (mem_rootSet_of_ne discriminant23Cubic_irreducible.ne_zero).mp hx
  have hxRoots : x ∈ (cubic L23).roots := by
    apply (mem_roots (cubic_monic L23).ne_zero).mpr
    simpa only [IsRoot, ← eval_map_algebraMap, show discriminant23Cubic = cubic ℚ by rfl,
      cubic_map] using hxEval
  have hMap := cubic_integral_splits.roots_map_of_injective (i := i) RingOfIntegers.coe_injective
  rw [cubic_map] at hMap
  rw [hMap] at hxRoots
  obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.mp hxRoots
  exact congrArg i (hFix r hr)

private theorem smul_mem_integral_cubic_roots (σ : Gal(L23/ℚ)) {r : 𝓞 L23}
    (hr : r ∈ (cubic (𝓞 L23)).roots) : σ • r ∈ (cubic (𝓞 L23)).roots := by
  rw [mem_roots (cubic_monic (𝓞 L23)).ne_zero] at hr ⊢
  simp only [IsRoot, cubic, eval_sub, eval_pow, eval_X, eval_one] at hr ⊢
  simpa only [smul_sub, smul_pow', smul_one, smul_zero] using congrArg (σ • ·) hr

/-- For every prime except 23, complete splitting in the sextic is equivalent
to splitting the cubic over the rational residue field. -/
theorem sextic_inertiaDegIn_eq_one_iff_cubic_splits {p : ℕ} (hp : p.Prime) (h23 : p ≠ 23) :
    (Ideal.span {(p : 𝓞 ℚ)}).inertiaDegIn (𝓞 L23) = 1 ↔
      ((X : (ZMod p)[X]) ^ 3 - X - 1).Splits := by
  change _ ↔ (cubic (ZMod p)).Splits
  let q := cutoffRationalPrime hp
  let : q.asIdeal.IsMaximal := q.isMaximal
  have hNorm : q.asIdeal.absNorm = p := cutoffRationalSpan_absNorm p
  obtain ⟨P₀⟩ := (inferInstance : Nonempty (q.asIdeal.primesOver (𝓞 L23)))
  let P : HeightOneSpectrum (𝓞 L23) :=
    ⟨P₀.val, P₀.property.1, Ideal.ne_bot_of_mem_primesOver q.ne_bot P₀.property⟩
  let hOver : P.asIdeal.LiesOver q.asIdeal := P₀.property.2
  let : P.asIdeal.LiesOver q.asIdeal := hOver
  let : P.asIdeal.IsPrime := P.isPrime
  let : P.asIdeal.IsMaximal := P.isMaximal
  let R := (𝓞 L23) ⧸ P.asIdeal
  let : Field R := Ideal.Quotient.field _
  let mk : 𝓞 L23 →+* R := Ideal.Quotient.mk P.asIdeal
  have hp0 : (p : R) = 0 := by
    rw [← map_natCast mk, Ideal.Quotient.eq_zero_iff_mem]
    exact (Ideal.mem_of_liesOver P.asIdeal q.asIdeal (p : 𝓞 ℚ)).mp
      (Ideal.subset_span (Set.mem_singleton _))
  let : CharP R p := (CharP.charP_iff_prime_eq_zero hp).mpr hp0
  let : Fact p.Prime := ⟨hp⟩
  let : Fact (Nat.Prime 23) := ⟨by decide +kernel⟩
  let z := ZMod.castHom (dvd_refl p) R
  have h23R : (23 : R) ≠ 0 := by
    rw [← map_ofNat z]
    intro hz
    exact ZMod.prime_ne_zero p 23 h23 (z.injective (hz.trans (map_zero z).symm))
  have hmap := cubic_integral_splits.roots_map_of_ne_zero (φ := mk) (by
    rw [cubic_map]
    exact (cubic_monic R).ne_zero)
  rw [cubic_map] at hmap
  have hNodup : ((cubic (𝓞 L23)).roots.map mk).Nodup := hmap ▸ nodup_roots (cubic_separable R h23R)
  have hInj := Multiset.inj_on_of_nodup_map hNodup
  have hsR : (cubic R).Splits := by
    rw [← cubic_map mk]
    exact cubic_integral_splits.map mk
  let σ := discriminant23RationalFrobenius P
  have hσ := discriminant23RationalFrobenius_isArith P
  have hFrob (r : 𝓞 L23) : mk (σ • r) = (mk r) ^ p := by
    have h := hσ.mk_apply r
    rw [← hOver.over, ← Submodule.cardQuot_apply, ← Ideal.absNorm_apply, hNorm] at h
    exact h
  have hDegree := Ideal.inertiaDegIn_eq_inertiaDeg q.asIdeal P.asIdeal Gal(L23/ℚ)
  have hOrder := orderOf_isArithFrobAt_eq_inertiaDeg q P hOver
    (discriminant23_galois_unramified_at_rat_prime q (hNorm.trans_ne h23) P hOver) σ hσ
  have hOne : (Ideal.span {(p : 𝓞 ℚ)}).inertiaDegIn (𝓞 L23) = 1 ↔ σ = 1 := by
    change q.asIdeal.inertiaDegIn (𝓞 L23) = 1 ↔ _
    rw [hDegree, ← hOrder, orderOf_eq_one_iff]
  rw [hOne]
  have hRange (x : R) : x ∈ z.range ↔ x ^ p = x := by
    change x ∈ (ZMod.castHom (dvd_refl p) R).fieldRange ↔ _
    rw [ZMod.fieldRange_castHom_eq_bot]
    exact Subfield.mem_bot_iff_pow_eq_self R p
  constructor
  · intro hσ1
    refine Splits.of_splits_map_of_injective (i := z) z.injective (by rwa [cubic_map]) ?_
    intro x hx
    rw [cubic_map, hmap] at hx
    obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.mp hx
    apply (hRange (mk r)).mpr
    simpa only [hσ1, one_smul] using (hFrob r).symm
  · intro hs
    have hRoots := hs.roots_map_of_injective (i := z) z.injective
    rw [cubic_map] at hRoots
    apply eq_one_of_fixes_integral_cubic_roots σ
    intro r hr
    have hx : mk r ∈ (cubic R).roots := by
      rw [hmap]
      exact Multiset.mem_map.mpr ⟨r, hr, rfl⟩
    rw [hRoots] at hx
    obtain ⟨x, _, hx⟩ := Multiset.mem_map.mp hx
    exact hInj _ (smul_mem_integral_cubic_roots σ hr) _ hr
      ((hFrob r).trans ((hRange (mk r)).mp ⟨x, hx⟩))

/-- The same condition is a single polynomial divisibility test over `ZMod p`. -/
theorem sextic_inertiaDegIn_eq_one_iff_cubic_dvd {p : ℕ} (hp : p.Prime) (h23 : p ≠ 23) :
    (Ideal.span {(p : 𝓞 ℚ)}).inertiaDegIn (𝓞 L23) = 1 ↔
      ((X : (ZMod p)[X]) ^ 3 - X - 1) ∣ X ^ p - X := by
  rw [sextic_inertiaDegIn_eq_one_iff_cubic_splits hp h23]
  change (cubic (ZMod p)).Splits ↔ cubic (ZMod p) ∣ X ^ p - X
  let : Fact p.Prime := ⟨hp⟩
  let : NeZero p := ⟨hp.ne_zero⟩
  let : Fact (Nat.Prime 23) := ⟨by decide +kernel⟩
  have h23' : (23 : ZMod p) ≠ 0 := ZMod.prime_ne_zero p 23 h23
  have hPoly := FiniteField.X_pow_card_sub_X_ne_zero (ZMod p) hp.one_lt
  have hRoots : (X ^ p - X : (ZMod p)[X]).roots = (Finset.univ : Finset (ZMod p)).val := by
    simpa only [ZMod.card] using FiniteField.roots_X_pow_card_sub_X (ZMod p)
  have hSplit : (X ^ p - X : (ZMod p)[X]).Splits := by
    rw [splits_iff_card_roots, hRoots, ← Finset.card_def, Finset.card_univ, ZMod.card,
      FiniteField.X_pow_card_sub_X_natDegree_eq (ZMod p) hp.one_lt]
  refine ⟨fun hf => hf.dvd_of_roots_le_roots (cubic_monic _).ne_zero ?_, hSplit.of_dvd hPoly⟩
  rw [hRoots, Multiset.le_iff_subset (nodup_roots (cubic_separable _ h23'))]
  exact fun x _ ↦ Finset.mem_univ x

private def fallingPolynomial (R : Type*) [CommRing R] (m : ℕ) : R[X] :=
  ∏ j ∈ range m, (X - C (j : R))

private theorem falling_monic {R : Type*} [CommRing R] (m : ℕ) :
    (fallingPolynomial R m).Monic :=
  monic_prod_of_monic _ _ fun _ _ ↦ monic_X_sub_C _

private theorem falling_splits {R : Type*} [CommRing R] (m : ℕ) :
    (fallingPolynomial R m).Splits :=
  Splits.prod fun _ _ ↦ Splits.X_sub_C _


private theorem frobeniusPolynomial_dvd_falling {p m : ℕ} (hp : p.Prime) (hm : p ≤ m) :
    (X ^ p - X : (ZMod p)[X]) ∣ fallingPolynomial (ZMod p) m := by
  let : Fact p.Prime := ⟨hp⟩
  let : NeZero p := ⟨hp.ne_zero⟩
  have hRoots : (X ^ p - X : (ZMod p)[X]).roots = (univ : Finset (ZMod p)).val := by
    simpa only [ZMod.card] using FiniteField.roots_X_pow_card_sub_X (ZMod p)
  have hSplit : (X ^ p - X : (ZMod p)[X]).Splits := by
    rw [splits_iff_card_roots, hRoots, ← Finset.card_def, card_univ, ZMod.card,
      FiniteField.X_pow_card_sub_X_natDegree_eq (ZMod p) hp.one_lt]
  apply hSplit.dvd_of_roots_le_roots (FiniteField.X_pow_card_sub_X_ne_zero _ hp.one_lt)
  rw [hRoots, Multiset.le_iff_subset (univ : Finset (ZMod p)).nodup]
  intro x _
  rw [mem_roots (falling_monic m).ne_zero]
  change (fallingPolynomial (ZMod p) m).eval x = 0
  rw [fallingPolynomial, eval_prod]
  exact prod_eq_zero (mem_range.mpr (x.val_lt.trans_le hm)) (by simp)

/-- The content of the integer remainder, with a nonnegative sign. -/
def factorialRemainderContent (m : ℕ) : ℕ :=
  ((fallingPolynomial ℤ m) %ₘ (cubic ℤ)).content.natAbs

/-- Each unramified prime at most the factorial length reads its own
complete-splitting test from the same integer remainder. -/
theorem dvd_factorialRemainderContent_iff {p m : ℕ} (hp : p.Prime) (h23 : p ≠ 23)
    (hm : p ≤ m) :
    p ∣ factorialRemainderContent m ↔
      (Ideal.span {(p : 𝓞 ℚ)}).inertiaDegIn (𝓞 L23) = 1 := by
  let : Fact p.Prime := ⟨hp⟩
  let F := fallingPolynomial ℤ m
  let f := cubic ℤ
  let r := F %ₘ f
  let z : ℤ →+* ZMod p := Int.castRingHom _
  have hMapZero : r.map z = 0 ↔ (p : ℤ) ∣ r.content := by
    rw [dvd_content_iff_C_dvd, C_dvd_iff_dvd_coeff]
    constructor
    · intro h n
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
      change z (r.coeff n) = 0
      simpa only [coeff_map, coeff_zero] using congrArg (fun q : (ZMod p)[X] ↦ q.coeff n) h
    · intro h
      ext n
      rw [coeff_map, coeff_zero]
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr (h n)
  have hF : F.map z = fallingPolynomial (ZMod p) m := by
    simp [F, fallingPolynomial, Polynomial.map_prod, z]
  have hf : f.map z = cubic (ZMod p) := cubic_map z
  have hRed : r.map z = fallingPolynomial (ZMod p) m %ₘ (cubic (ZMod p)) := by
    change (F %ₘ f).map z = _
    rw [Polynomial.map_modByMonic z (cubic_monic ℤ), hf, hF]
  have hMonic : (cubic (ZMod p)).Monic := hf ▸ (cubic_monic ℤ).map z
  change p ∣ r.content.natAbs ↔ _
  rw [← Int.natCast_dvd, ← hMapZero, hRed, modByMonic_eq_zero_iff_dvd hMonic]
  constructor
  · intro h
    exact (sextic_inertiaDegIn_eq_one_iff_cubic_splits hp h23).mpr
      ((falling_splits m).of_dvd (falling_monic m).ne_zero h)
  · intro h
    exact dvd_trans ((sextic_inertiaDegIn_eq_one_iff_cubic_dvd hp h23).mp h)
      (frobeniusPolynomial_dvd_falling hp hm)

#print axioms sextic_inertiaDegIn_eq_one_iff_cubic_splits
#print axioms sextic_inertiaDegIn_eq_one_iff_cubic_dvd
#print axioms dvd_factorialRemainderContent_iff

end
end SuperZetaResearch.Discriminant23SplitMass
