import Discriminant23CutoffAudit
import Mathlib.Algebra.CharP.Frobenius

/-! The Frobenius partners in the actual sextic residue fields. Arithmetic
Frobenius acts on the already conjugated coefficient. The resulting order
is detected by reduction of the integral cubic roots at every good prime. -/

namespace SuperZetaResearch.Discriminant23SplitMass

open FieldTarget Finset IsDedekindDomain NumberField Polynomial
open scoped NumberField Pointwise
open private cubic cubic_map cubic_monic cubic_separable cubic_integral_splits
  eq_one_of_fixes_integral_cubic_roots smul_mem_integral_cubic_roots from Discriminant23FactorialSplitMask
open private roots_fixed_of_frob_card frobenius_cubic_fixed_count from Discriminant23CubicRootTrace

noncomputable section

local notation "L23" => Discriminant23GaloisField
local notation "G23" => (L23 ≃ₐ[ℚ] L23)
local notation "O23" => (𝓞 L23)

private theorem cutoff_residue_char {p : ℕ} (hp : p.Prime) (P : HeightOneSpectrum O23)
    (hP : P.asIdeal.LiesOver (cutoffRationalPrime hp).asIdeal) :
    CharP (O23 ⧸ P.asIdeal) p := by
  let : P.asIdeal.IsMaximal := P.isMaximal
  let : Field (O23 ⧸ P.asIdeal) := Ideal.Quotient.field _
  apply (CharP.charP_iff_prime_eq_zero hp).mpr
  rw [← map_natCast (Ideal.Quotient.mk P.asIdeal), Ideal.Quotient.eq_zero_iff_mem]
  exact (Ideal.mem_of_liesOver P.asIdeal (cutoffRationalPrime hp).asIdeal (p : 𝓞 ℚ)).mp
    (Ideal.subset_span (Set.mem_singleton _))

/-- Frobenius lifts powering in the residue field at the fixed place. -/
theorem cutoff_residue_frobenius_pow {p : ℕ} (hp : p.Prime) (P : HeightOneSpectrum O23)
    (hP : P.asIdeal.LiesOver (cutoffRationalPrime hp).asIdeal) (j : ℕ) (a : O23) :
    Ideal.Quotient.mk P.asIdeal (discriminant23RationalFrobenius P ^ j • a) =
      (Ideal.Quotient.mk P.asIdeal a) ^ (p ^ j) := by
  let mk := Ideal.Quotient.mk P.asIdeal
  let g := discriminant23RationalFrobenius P
  have hFrob (x : O23) : mk (g • x) = (mk x)^p := by
    have h := (discriminant23RationalFrobenius_isArith P).mk_apply x
    rw [← hP.over, ← Submodule.cardQuot_apply, ← Ideal.absNorm_apply] at h
    change mk (g • x) = (mk x) ^ (Ideal.span {(p : 𝓞 ℚ)}).absNorm at h
    rwa [cutoffRationalSpan_absNorm] at h
  change mk (g^j • a) = (mk a)^(p^j)
  induction j with
  | zero => simp
  | succ j ih => rw [pow_succ' g, mul_smul, hFrob, ih, ← pow_mul, ← pow_succ]

/-- The linear coefficient congruence at a rational place keeps the same
order as equation (13), with no commutation hypothesis on the marks. -/
theorem cutoff_ordered_coefficient_sum {p : ℕ} (hp : p.Prime) (P : HeightOneSpectrum O23)
    (hP : P.asIdeal.LiesOver (cutoffRationalPrime hp).asIdeal)
    {I : Type*} (s : Finset I) (c : G23) (label : I → G23) (a : I → O23)
    (z : I → O23 ⧸ P.asIdeal) (j : ℕ) :
    (∑ i ∈ s, Ideal.Quotient.mk P.asIdeal ((c * label i) • a i) * z i) ^ (p^j) =
      ∑ i ∈ s, Ideal.Quotient.mk P.asIdeal
        ((discriminant23RationalFrobenius P^j * c * label i) • a i) * (z i) ^ (p^j) := by
  let R := O23 ⧸ P.asIdeal
  let : Fact p.Prime := ⟨hp⟩
  let : CharP R p := cutoff_residue_char hp P hP
  rw [← iterateFrobenius_def (R := R) p j, map_sum]
  apply sum_congr rfl
  intro i _
  simp only [map_mul, iterateFrobenius_def]
  rw [← cutoff_residue_frobenius_pow hp P hP j ((c * label i) • a i),
    ← mul_smul, ← mul_assoc]

/-- The induced prime is conjugated by the involution attached to the
embedding label. -/
theorem cutoff_ordered_partner_prime (P : HeightOneSpectrum O23)
    (c label : G23) (j : ℕ) :
    (discriminant23RationalFrobenius P^j * c * label)⁻¹ • P.asIdeal =
      (label⁻¹ * c⁻¹ * label) • (label⁻¹ • P.asIdeal) := by
  let g := discriminant23RationalFrobenius P
  let : P.asIdeal.IsPrime := P.isPrime
  have hg : g ∈ MulAction.stabilizer G23 P.asIdeal :=
    (discriminant23RationalFrobenius_isArith P).mem_stabilizer
  have hpow : (g^j)⁻¹ • P.asIdeal = P.asIdeal :=
    MulAction.mem_stabilizer_iff.mp ((MulAction.stabilizer G23 P.asIdeal).inv_mem
      ((MulAction.stabilizer G23 P.asIdeal).pow_mem hg j))
  change (g^j * c * label)⁻¹ • P.asIdeal = _
  rw [mul_inv_rev, mul_inv_rev, mul_smul, mul_smul, hpow, mul_smul, smul_inv_smul, mul_smul]

/-- A marked embedding commuting with the involution retains the same
conjugate prime as in the central calculation. -/
theorem cutoff_ordered_partner_prime_of_commute (P : HeightOneSpectrum O23)
    {c label : G23} (hc : c * c = 1) (hlabel : Commute c label) (j : ℕ) :
    (discriminant23RationalFrobenius P^j * c * label)⁻¹ • P.asIdeal =
      c • (label⁻¹ • P.asIdeal) := by
  rw [cutoff_ordered_partner_prime, inv_eq_of_mul_eq_one_right hc,
    ← hlabel.inv_right.eq, mul_assoc, inv_mul_cancel, mul_one]

/-- Conjugation can be moved to the front if Frobenius is taken at the
conjugate coefficient prime. -/
theorem cutoff_ordered_partner_conjugate_frobenius (P : HeightOneSpectrum O23)
    (c label : G23) (j : ℕ) :
    let g := discriminant23RationalFrobenius P
    let g' := MulAut.conj c⁻¹ g
    IsArithFrobAt (𝓞 ℚ) g' (c⁻¹ • P.asIdeal) ∧
      g^j * c * label = c * g'^j * label := by
  dsimp only
  constructor
  · exact (discriminant23RationalFrobenius_isArith P).conj (c⁻¹)
  · let g := discriminant23RationalFrobenius P
    change g^j * c * label = c * (MulAut.conj c⁻¹ g)^j * label
    rw [← map_pow, MulAut.conj_apply, inv_inv, ← mul_assoc c (c⁻¹ * g^j) c,
      ← mul_assoc c c⁻¹ (g^j), mul_inv_cancel, one_mul]

private theorem cutoff_root_reduction_inj {p : ℕ} (hp : p.Prime) (h23 : p ≠ 23)
    (P : HeightOneSpectrum O23) (hP : P.asIdeal.LiesOver (cutoffRationalPrime hp).asIdeal) :
    Set.InjOn (Ideal.Quotient.mk P.asIdeal) {x | x ∈ (cubic O23).roots} := by
  let R := O23 ⧸ P.asIdeal
  let : P.asIdeal.IsMaximal := P.isMaximal
  let : Field R := Ideal.Quotient.field _
  let : CharP R p := cutoff_residue_char hp P hP
  let : Fact p.Prime := ⟨hp⟩
  let : Fact (Nat.Prime 23) := ⟨by decide +kernel⟩
  let mk : O23 →+* R := Ideal.Quotient.mk P.asIdeal
  let cast := ZMod.castHom (dvd_refl p) R
  have h23R : (23 : R) ≠ 0 := by
    rw [← map_ofNat cast]
    intro h
    exact ZMod.prime_ne_zero p 23 h23 (cast.injective (h.trans (map_zero cast).symm))
  have hMap := cubic_integral_splits.roots_map_of_ne_zero (φ := mk) (by
    rw [cubic_map]
    exact (cubic_monic R).ne_zero)
  rw [cubic_map] at hMap
  have hNodup : ((cubic O23).roots.map mk).Nodup := hMap ▸ nodup_roots (cubic_separable R h23R)
  exact Multiset.inj_on_of_nodup_map hNodup

/-- Reduction at a good prime remains faithful on the marked cubic roots. -/
theorem cutoff_residue_marks_eq_iff {p : ℕ} (hp : p.Prime) (h23 : p ≠ 23)
    (P : HeightOneSpectrum O23) (hP : P.asIdeal.LiesOver (cutoffRationalPrime hp).asIdeal)
    (a b : G23) :
    (∀ x ∈ (cubic O23).roots, Ideal.Quotient.mk P.asIdeal (a • x) =
      Ideal.Quotient.mk P.asIdeal (b • x)) ↔ a = b := by
  constructor
  · intro h
    have he : a⁻¹ * b = 1 := eq_one_of_fixes_integral_cubic_roots _ fun x hx ↦ by
      have hx' := cutoff_root_reduction_inj hp h23 P hP
        (smul_mem_integral_cubic_roots a hx) (smul_mem_integral_cubic_roots b hx) (h x hx)
      rw [mul_smul, ← hx', inv_smul_smul]
    exact inv_mul_eq_one.mp he
  · rintro rfl x hx
    rfl

theorem cutoff_ordered_partner_separation {p : ℕ} (hp : p.Prime) (h23 : p ≠ 23)
    (P : HeightOneSpectrum O23) (hP : P.asIdeal.LiesOver (cutoffRationalPrime hp).asIdeal)
    (c label : G23) (j : ℕ) (hne : ¬ Commute (discriminant23RationalFrobenius P^j) c) :
    ∃ x ∈ (cubic O23).roots,
      Ideal.Quotient.mk P.asIdeal ((discriminant23RationalFrobenius P^j * c * label) • x) ≠
        Ideal.Quotient.mk P.asIdeal ((c * discriminant23RationalFrobenius P^j * label) • x) := by
  classical
  by_contra! h
  apply hne
  exact mul_right_cancel ((cutoff_residue_marks_eq_iff hp h23 P hP _ _).mp h)

/-- At a three-cycle prime, every odd mark distinguishes the order already
at the first Frobenius step. -/
theorem cutoff_ordered_partner_separation_of_no_root {p : ℕ} (hp : p.Prime) (h23 : p ≠ 23)
    (hNoRoot : discriminant23CubicRootCount p = 0)
    (P : HeightOneSpectrum O23) (hP : P.asIdeal.LiesOver (cutoffRationalPrime hp).asIdeal)
    (c label : G23) (hc : discriminant23PermutationSign c ≠ 1) :
    ∃ x ∈ (cubic O23).roots,
      Ideal.Quotient.mk P.asIdeal ((discriminant23RationalFrobenius P * c * label) • x) ≠
        Ideal.Quotient.mk P.asIdeal ((c * discriminant23RationalFrobenius P * label) • x) := by
  classical
  let g := discriminant23RationalFrobenius P
  obtain ⟨hCard, hRoots⟩ := roots_fixed_of_frob_card hp h23 P hP
  have hCount := frobenius_cubic_fixed_count g hCard
  rw [hRoots, hNoRoot] at hCount
  have hClass : g ≠ 1 ∧ g ∈ discriminant23QuadraticSubfield.fixingSubgroup := by
    by_cases hOne : g = 1
    · norm_num [hOne] at hCount
    · refine ⟨hOne, ?_⟩
      by_contra hEven
      norm_num [hOne, hEven] at hCount
  have hDist : ∀ g' c' : Equiv.Perm (Fin 3), (Equiv.Perm.sign g' : ℤ) = 1 →
      g' ≠ 1 → (Equiv.Perm.sign c' : ℤ) ≠ 1 → g' * c' ≠ c' * g' := by
    decide +kernel
  let e := discriminant23GaloisPermutation
  have hSign : (Equiv.Perm.sign (e g) : ℤ) = 1 :=
    (discriminant23_sign_eq_one_iff_fixes_quadratic g).mpr hClass.2
  have hNe : e g ≠ 1 := fun h ↦ hClass.1 (e.injective (h.trans (map_one e).symm))
  have hNotCommute : ¬ Commute g c := by
    intro h
    apply hDist (e g) (e c) hSign hNe hc
    exact (map_mul e g c).symm.trans ((congrArg e h.eq).trans (map_mul e c g))
  simpa only [pow_one] using
    cutoff_ordered_partner_separation hp h23 P hP c label 1 (by
      simpa only [pow_one] using hNotCommute)

theorem cutoff_193_has_distinct_ordered_coefficients (P : HeightOneSpectrum O23)
    (hP : P.asIdeal.LiesOver (cutoffRationalPrime
      same_mod23_distinct_cubic_root_counts.2.1).asIdeal)
    (c label : G23) (hc : discriminant23PermutationSign c ≠ 1) :
    ∃ x ∈ (cubic O23).roots,
      Ideal.Quotient.mk P.asIdeal ((discriminant23RationalFrobenius P * c * label) • x) ≠
        Ideal.Quotient.mk P.asIdeal ((c * discriminant23RationalFrobenius P * label) • x) :=
  cutoff_ordered_partner_separation_of_no_root same_mod23_distinct_cubic_root_counts.2.1
    (by decide +kernel) same_mod23_distinct_cubic_root_counts.2.2.2.2 P hP c label hc

#print axioms cutoff_residue_frobenius_pow
#print axioms cutoff_ordered_coefficient_sum
#print axioms cutoff_ordered_partner_prime
#print axioms cutoff_ordered_partner_prime_of_commute
#print axioms cutoff_ordered_partner_conjugate_frobenius
#print axioms cutoff_residue_marks_eq_iff
#print axioms cutoff_ordered_partner_separation
#print axioms cutoff_ordered_partner_separation_of_no_root
#print axioms cutoff_193_has_distinct_ordered_coefficients

end

end SuperZetaResearch.Discriminant23SplitMass
