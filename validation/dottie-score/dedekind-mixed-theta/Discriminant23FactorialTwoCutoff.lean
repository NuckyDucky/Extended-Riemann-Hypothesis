import DedekindFactorialCutoffArea
import Discriminant23FactorialSplitMask

/-! The cutoff index for the discriminant-23 sextic uses the content
of one falling-factorial remainder modulo `X^3 - X - 1`. -/

namespace SuperZetaResearch.Discriminant23SplitMass

open ArtinPrimitiveRootsConjecture FieldTarget Finset NumberField RampPrimeWindow Set
open scoped NumberField Classical
open private galois_unramified_prime_count from DedekindGaloisSplitCells
open private zetaContinuation zetaContinuation_spec regularization regularization_spec from DedekindRelativeRampArea
open private nestedGcdIndex_pos from FactorialTwoCutoffIndex

noncomputable section

local notation "F23" => (discriminant23QuadraticSubfield : Type)
local notation "L23" => Discriminant23GaloisField

/-- The rational prime has the same inertia degree using integer or
rational ring-of-integers coordinates. -/
private theorem inertiaDegIn_rat_eq (K : Type*) [Field K] [NumberField K] [IsGalois ℚ K]
    {p : ℕ} (hp : p.Prime) :
    (Ideal.span {(p : 𝓞 ℚ)}).inertiaDegIn (𝓞 K) =
      (Ideal.span {(p : ℤ)}).inertiaDegIn (𝓞 K) := by
  let I : Ideal ℤ := Ideal.span {(p : ℤ)}
  let J : Ideal (𝓞 ℚ) := Ideal.span {(p : 𝓞 ℚ)}
  let f : ℤ →+* 𝓞 ℚ := algebraMap ℤ (𝓞 ℚ)
  let : Fact p.Prime := ⟨hp⟩
  let : I.IsMaximal := Int.ideal_span_isMaximal_of_prime p
  let : J.IsMaximal := (cutoffRationalPrime hp).isMaximal
  let : J.IsPrime := Ideal.IsMaximal.isPrime inferInstance
  have hf : f = Rat.ringOfIntegersEquiv.symm.toRingHom := Subsingleton.elim _ _
  have hSurj : Function.Surjective f := hf.symm ▸ Rat.ringOfIntegersEquiv.symm.surjective
  have hInj : Function.Injective f := hf.symm ▸ Rat.ringOfIntegersEquiv.symm.injective
  have hMap : I.map f = J := by simp [I, J, Ideal.map_span]
  let : J.LiesOver I := ⟨by
    change I = Ideal.comap f J
    rw [← hMap, Ideal.comap_map_of_bijective f ⟨hInj, hSurj⟩]⟩
  obtain ⟨P⟩ := Ideal.nonempty_primesOver (R := 𝓞 ℚ) (S := 𝓞 K) J
  let : P.val.IsPrime := P.property.1
  let : P.val.LiesOver J := P.property.2
  let : P.val.LiesOver I := Ideal.LiesOver.trans P.val J I
  let : MulSemiringAction Gal(K/ℚ) (𝓞 K) := IsIntegralClosure.MulSemiringAction ℤ ℚ K (𝓞 K)
  let : IsGaloisGroup Gal(K/ℚ) (𝓞 ℚ) (𝓞 K) :=
    IsGaloisGroup.of_isFractionRing Gal(K/ℚ) (𝓞 ℚ) (𝓞 K) ℚ K
  let : IsGaloisGroup Gal(K/ℚ) ℤ (𝓞 K) := IsGaloisGroup.of_isFractionRing Gal(K/ℚ) ℤ (𝓞 K) ℚ K
  have hN := Ideal.absNorm_pow_inertiaDeg J P.val
  change (Ideal.span {(p : 𝓞 ℚ)}).absNorm ^ _ = _ at hN
  rw [cutoffRationalSpan_absNorm] at hN
  have hDeg := Nat.pow_right_injective hp.two_le (hN.trans (Ideal.pow_inertiaDeg p P.val).symm)
  change J.inertiaDegIn (𝓞 K) = I.inertiaDegIn (𝓞 K)
  rw [Ideal.inertiaDegIn_eq_inertiaDeg J P.val Gal(K/ℚ),
    Ideal.inertiaDegIn_eq_inertiaDeg I P.val Gal(K/ℚ), hDeg]

private theorem sexticSplit_iff_inertiaDegIn {p : ℕ} (hp : p.Prime)
    (hdisc : ¬ (p : ℤ) ∣ discr L23) :
    rationalPrimeSplitsCompletely L23 p ↔
      (Ideal.span {(p : 𝓞 ℚ)}).inertiaDegIn (𝓞 L23) = 1 := by
  let I : Ideal ℤ := Ideal.span {(p : ℤ)}
  rw [inertiaDegIn_rat_eq L23 hp]
  change (I.primesOver (𝓞 L23)).ncard = Module.finrank ℚ L23 ↔ I.inertiaDegIn (𝓞 L23) = 1
  have hCount : (I.primesOver (𝓞 L23)).ncard * I.inertiaDegIn (𝓞 L23) = Module.finrank ℚ L23 :=
    galois_unramified_prime_count L23 hp hdisc
  constructor
  · intro h
    apply Nat.eq_of_mul_eq_mul_left (show 0 < Module.finrank ℚ L23 from Module.finrank_pos)
    simpa only [h, mul_one] using hCount
  · intro h
    simpa only [h, mul_one] using hCount

/-- A single integer remainder supplies the split mask for all base-split
primes in the prefix. -/
theorem discriminant23_cutoff_split_mask (x : ℝ) :
    ∀ p ∈ relativeGoodSplitPrimes F23 L23 ⌊2 * x⌋₊,
      p ∣ factorialRemainderContent ⌊2 * x⌋₊ ↔ rationalPrimeSplitsCompletely L23 p := by
  intro p hp
  have hp' := mem_filter.mp hp
  have hPrime : p.Prime := hp'.2.1.1
  have h23 : p ≠ 23 := by
    intro h
    subst p
    apply hp'.2.1.2.1
    rw [discriminant23_quadratic_discriminant]
    norm_num
  have hLe : p ≤ ⌊2 * x⌋₊ := Nat.le_of_lt_succ (mem_range.mp hp'.1)
  exact (dvd_factorialRemainderContent_iff hPrime h23 hLe).trans
    (sexticSplit_iff_inertiaDegIn hPrime hp'.2.1.2.2).symm

theorem discriminant23FactorialTwoCutoff_error {x : ℝ} (hx : 2 ≤ x) :
    let D := factorialRemainderContent ⌊2 * x⌋₊
    let err := relativeGoodTwoCutoffScore F23 L23 x - relativeFactorialTwoCutoffScore F23 L23 D x
    0 ≤ err ∧ err ≤ 30 * Real.log (2 * x) := by
  let : Algebra.IsQuadraticExtension ℚ F23 := ⟨discriminant23QuadraticSubfield_finrank⟩
  have h := relativeFactorialTwoCutoffScore_error F23 L23 hx _ (discriminant23_cutoff_split_mask x)
  dsimp only at h ⊢
  rw [discriminant23_galois_field_finrank] at h
  rw [show 5 * ((6 : ℕ) : ℝ) = 30 by norm_num] at h
  exact h

/-- In the sextic, the cofinal upper bound can be stated entirely using the
falling-factorial mask and the nested gcd index. -/
theorem discriminant23RH_of_factorial_cutoff_bound
    (hDirichlet : ∀ (m : ℕ) [NeZero m] (χ : DirichletCharacter ℂ m), StripZerosOnLine χ.LFunction)
    (hBound : RelativeFactorialCutoffWindowUpperBound F23 L23
      (fun x ↦ factorialRemainderContent ⌊2 * x⌋₊)) : DedekindZetaRH L23 := by
  let : Algebra.IsQuadraticExtension ℚ F23 := ⟨discriminant23QuadraticSubfield_finrank⟩
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : IsCyclic (F23 ≃ₐ[ℚ] F23) := isCyclic_of_prime_card (p := 2) (by
    rw [IsGalois.card_aut_eq_finrank, discriminant23QuadraticSubfield_finrank])
  let : IsAbelianGalois ℚ F23 := { toIsGalois := inferInstance, toIsMulCommutative := inferInstance }
  apply dedekindZetaRH_of_relative_two_cutoff_area_of_base_regularized_ne_zero F23 L23
  · intro s hs
    exact dedekind_regularization_ne_zero_of_dirichlet_of_abelian F23 hDirichlet
      (zetaContinuation_spec F23).1 (regularization_spec F23).1 (regularization_spec F23).2 hs
  · exact relativeDedekindTwoCutoffArea_of_factorial_cutoff_bound F23 L23 _
      (fun x _ ↦ discriminant23_cutoff_split_mask x) hBound

/-- The cube of the nonsplit index over the square of the comparison
index, using the degrees six and two of the tower. -/
def discriminant23CutoffIndexRatio (x : ℝ) : ℝ :=
  let S := relativeGoodSplitPrimes F23 L23 ⌊2 * x⌋₊
  let b : ℕ := ⌊x / 2⌋₊
  let D := factorialRemainderContent ⌊2 * x⌋₊
  (factorialTwoCutoffIndex S D b x : ℝ) ^ 3 / (factorialTwoCutoffIndex S 1 b x : ℝ) ^ 2

theorem discriminant23CutoffIndexRatio_error {x : ℝ} (hx : 2 ≤ x) :
    let b : ℕ := ⌊x / 2⌋₊
    let D := factorialRemainderContent ⌊2 * x⌋₊
    let e := Real.log (discriminant23CutoffIndexRatio x) / (b : ℝ) -
      relativeFactorialTwoCutoffScore F23 L23 D x
    0 ≤ e ∧ e ≤ 20 * Real.log (2 * x) := by
  let S := relativeGoodSplitPrimes F23 L23 ⌊2 * x⌋₊
  let b : ℕ := ⌊x / 2⌋₊
  let D := factorialRemainderContent ⌊2 * x⌋₊
  let J (m : ℕ) : ℝ := factorialTwoCutoffIndex S m b x
  have hs (p : ℕ) (hp : p ∈ S) : p.Prime := (mem_filter.mp hp).2.1.1
  have hS : S ⊆ range (⌊2 * x⌋₊ + 1) := filter_subset _ _
  have hf : S.filter (fun p ↦ ¬ p ∣ (1 : ℕ)) = S := filter_eq_self.mpr fun p hp hd ↦
    (hs p hp).ne_one (Nat.dvd_one.mp hd)
  have hRounding := factorialTwoCutoffIndex_normalized_rounding S hs 1 hx hS
  rw [hf] at hRounding
  change 0 ≤ twoCutoffPrimeMass S x - Real.log (J 1) / (2 * (b : ℝ)) ∧ _ at hRounding
  have hb : 0 < b := (Nat.le_floor_iff (by linarith : 0 ≤ x / 2)).2
    (by simpa using show 1 ≤ x / 2 by linarith)
  have hb0 : (b : ℝ) ≠ 0 := (Nat.cast_pos.mpr hb).ne'
  have hJ (m : ℕ) : J m ≠ 0 := by
    exact (Nat.cast_pos.mpr (nestedGcdIndex_pos (Nat.factorial_pos _) _ _) : 0 < J m).ne'
  have hLog : Real.log (discriminant23CutoffIndexRatio x) = 3 * Real.log (J D) - 2 * Real.log (J 1) := by
    change Real.log ((J D) ^ 3 / (J 1) ^ 2) = _
    simp only [Real.log_div (pow_ne_zero _ (hJ D)) (pow_ne_zero _ (hJ 1)), Real.log_pow, Nat.cast_ofNat]
  have hEq : Real.log (discriminant23CutoffIndexRatio x) / (b : ℝ) -
      relativeFactorialTwoCutoffScore F23 L23 D x =
      4 * (twoCutoffPrimeMass S x - Real.log (J 1) / (2 * (b : ℝ))) := by
    rw [hLog, relativeFactorialTwoCutoffScore, discriminant23_galois_field_finrank,
      discriminant23QuadraticSubfield_finrank]
    change (3 * Real.log (J D) - 2 * Real.log (J 1)) / (b : ℝ) -
        ((6 : ℝ) * (Real.log (J D) / (2 * (b : ℝ))) - (6 - 2) * twoCutoffPrimeMass S x) = _
    field_simp [hb0]
    ring
  dsimp only
  change 0 ≤ Real.log (discriminant23CutoffIndexRatio x) / (b : ℝ) - _ ∧ _
  rw [hEq]
  exact ⟨mul_nonneg (by norm_num) hRounding.1, by linarith only [hRounding.2]⟩

theorem discriminant23RH_of_cutoff_index_ratio_bound
    (hDirichlet : ∀ (m : ℕ) [NeZero m] (χ : DirichletCharacter ℂ m), StripZerosOnLine χ.LFunction)
    (hBound : ∀ ε : ℝ, 0 < ε → ∃ δ > 0, ∃ C > 0, ∀ U₀ : ℝ,
      ∃ U ≥ U₀, ∀ u ∈ Icc U ((1 + δ) * U),
        Real.log (discriminant23CutoffIndexRatio (Real.exp u)) / (⌊Real.exp u / 2⌋₊ : ℝ) ≤
          C * Real.exp ((1 / 2 + ε) * u)) : DedekindZetaRH L23 := by
  apply discriminant23RH_of_factorial_cutoff_bound hDirichlet
  intro ε hε
  obtain ⟨δ, hδ, C, hC, hWindows⟩ := hBound ε hε
  refine ⟨δ, hδ, C, hC, fun U₀ ↦ ?_⟩
  obtain ⟨U, hU, hW⟩ := hWindows (max U₀ (Real.log 2))
  refine ⟨U, (le_max_left _ _).trans hU, fun u hu ↦ ?_⟩
  have hx : (2 : ℝ) ≤ Real.exp u := calc
    _ = Real.exp (Real.log 2) := (Real.exp_log (by norm_num : (0 : ℝ) < 2)).symm
    _ ≤ _ := Real.exp_le_exp.mpr ((le_max_right _ _).trans (hU.trans hu.1))
  exact (sub_nonneg.mp (discriminant23CutoffIndexRatio_error hx).1).trans (hW u hu)

#print axioms discriminant23_cutoff_split_mask
#print axioms discriminant23FactorialTwoCutoff_error
#print axioms discriminant23RH_of_factorial_cutoff_bound
#print axioms discriminant23CutoffIndexRatio_error
#print axioms discriminant23RH_of_cutoff_index_ratio_bound

end
end SuperZetaResearch.Discriminant23SplitMass
