import DedekindTwelfthRootTarget
import DedekindZetaZeroFree.Arithmetic.RayClasses.Characters.CharacterLift
import DedekindZetaZeroFree.Arithmetic.RayClasses.Representatives.FinitePrimeClassCompatibility

/-!
Level change for finite-order ray-class characters. The cofinal-modulus
argument is motivated by AxiomMath/erh-totally-real, in
`New.Reduction.Zeros.Criterion` and `New.Reduction.SelectedCofinalPolarFamilies`.
Here the character may be any ray-class character of the number field.
-/

namespace FieldTarget

open ArtinPrimitiveRootsConjecture DedekindZetaZeroFree IsDedekindDomain NumberField
open DedekindZetaZeroFree.HeckeCorollary
open DedekindZetaZeroFree.LargeSieve.RayBridge
open DedekindZetaZeroFree.LargeSieve.Sieve.Initial
open scoped NumberField

noncomputable section

variable (K : Type) [Field K] [NumberField K]

/-- Inducing a ray character removes the Euler factors at the newly
excluded primes. Factors at primes already excluded are equal to one. -/
theorem rayHeckeContinuation_lift_eq_mul_euler
    {m n : Ideal (𝓞 K)} (hm : m ≠ ⊥) (hn : n ≠ ⊥) (hmn : m ∣ n)
    (χ : RayClassCharacter K m) :
    Set.EqOn (rayHeckeContinuation hn (liftCharacter hmn χ))
      (fun w ↦ rayHeckeContinuation hm χ w *
        DedekindZetaZeroFree.HeckeCorollary.finiteEulerCorrection K χ
          (fullModulus n hn).finitePart.support w) ({1}ᶜ : Set ℂ) := by
  classical
  let S := (fullModulus n hn).finitePart.support
  have hCoprime (p : HeightOneSpectrum (𝓞 K)) :
      p ∉ S ↔ p.asIdeal ⊔ n = ⊤ :=
    prime_not_mem_fullModulus_support_iff n hn p
  have hZero (p : HeightOneSpectrum (𝓞 K)) (hp : p ∈ S) :
      liftCharacter hmn χ p.asIdeal = 0 := by
    rw [liftCharacter_apply, ite_eq_right (fun h ↦ (hCoprime p).mpr h hp)]
  have hAgree (p : HeightOneSpectrum (𝓞 K)) (hp : p ∉ S) :
      liftCharacter hmn χ p.asIdeal = χ p.asIdeal :=
    liftCharacter_apply_of_coprime hmn χ p.asIdeal ((hCoprime p).mp hp)
  apply rayHeckeContinuation_eqOn_of_right_match hn (liftCharacter hmn χ)
    ((rayHeckeContinuation_differentiableOn hm χ).mul
      (finiteEulerCorrection_differentiable K χ S).differentiableOn)
  intro w hw
  change rayHeckeContinuation hn (liftCharacter hmn χ) w =
    rayHeckeContinuation hm χ w * DedekindZetaZeroFree.HeckeCorollary.finiteEulerCorrection K χ S w
  rw [rayHeckeContinuation_eq_series hn _ hw, rayHeckeContinuation_eq_series hm χ hw]
  exact rayCharacter_eulerCorrection K n m hn hm (liftCharacter hmn χ) χ S hZero hAgree w hw

/-- The Euler correction is analytic and nonzero on the right half-plane. -/
theorem rayHecke_lift_same_orders
    {m n : Ideal (𝓞 K)} (hm : m ≠ ⊥) (hn : n ≠ ⊥) (hmn : m ∣ n)
    (χ : RayClassCharacter K m) {w : ℂ} (hw : 0 < w.re) (hw₁ : w ≠ 1) :
    (rayHeckeContinuation hn (liftCharacter hmn χ) w = 0 ↔
      rayHeckeContinuation hm χ w = 0) ∧
    analyticOrderNatAt (rayHeckeContinuation hn (liftCharacter hmn χ)) w =
      analyticOrderNatAt (rayHeckeContinuation hm χ) w := by
  let S := (fullModulus n hn).finitePart.support
  let C := DedekindZetaZeroFree.HeckeCorollary.finiteEulerCorrection K χ S
  have hEq := rayHeckeContinuation_lift_eq_mul_euler K hm hn hmn χ
  have hC := DedekindZetaZeroFree.HeckeCorollary.finiteEulerCorrection_ne_zero K χ
    (AbelianQuotient.rayCharacter_norm_le_one K m hm χ) S w hw
  constructor
  · rw [hEq hw₁, mul_eq_zero, or_iff_left hC]
  · have hAnalytic := (finiteEulerCorrection_differentiable K χ S).analyticAt w
    have hL := (rayHeckeContinuation_differentiableOn hm χ).analyticOnNhd
      isOpen_compl_singleton w hw₁
    have hNear : rayHeckeContinuation hn (liftCharacter hmn χ) =ᶠ[nhds w]
        rayHeckeContinuation hm χ * C :=
      Filter.eventually_of_mem (isOpen_compl_singleton.mem_nhds hw₁) fun _ hz ↦ hEq hz
    unfold analyticOrderNatAt
    rw [analyticOrderAt_congr hNear, analyticOrderAt_mul hL hAnalytic,
      hAnalytic.analyticOrderAt_eq_zero.mpr hC, add_zero]

theorem rayHecke_lift_same_counts
    {m n : Ideal (𝓞 K)} (hm : m ≠ ⊥) (hn : n ≠ ⊥) (hmn : m ∣ n)
    (χ : RayClassCharacter K m) (T : ℝ) (P : ℂ → Prop) :
    (rayHeckeCountingFunction hn (liftCharacter hmn χ)).stripZeroCount T P =
      (rayHeckeCountingFunction hm χ).stripZeroCount T P := by
  classical
  let f := rayHeckeCountingFunction hn (liftCharacter hmn χ)
  let g := rayHeckeCountingFunction hm χ
  have hNe {w : ℂ} (hw : w.re < 1) : w ≠ 1 := by
    rintro rfl
    exact lt_irrefl _ hw
  change f.stripZeroCount T P = g.stripZeroCount T P
  have hZeros : f.stripZeros T = g.stripZeros T := by
    ext w
    simp only [NonzeroEntireFunction.mem_stripZeros]
    apply and_congr_right
    intro hlo
    apply and_congr_right
    intro hhi
    apply and_congr_right
    intro _
    rw [show f w = 0 ↔ rayHeckeContinuation hn (liftCharacter hmn χ) w = 0 from
        rayHeckeCountingFunction_zero_iff hn _ (hNe hhi),
      show g w = 0 ↔ rayHeckeContinuation hm χ w = 0 from
        rayHeckeCountingFunction_zero_iff hm χ (hNe hhi)]
    exact (rayHecke_lift_same_orders K hm hn hmn χ hlo (hNe hhi)).1
  simp only [NonzeroEntireFunction.stripZeroCount, hZeros]
  refine Finset.sum_congr rfl fun w hw ↦ ?_
  obtain ⟨hlo, hhi, _, _⟩ := (g.mem_stripZeros T w).mp (Finset.mem_filter.mp hw).1
  rw [show analyticOrderNatAt f.toFun w =
        analyticOrderNatAt (rayHeckeContinuation hn (liftCharacter hmn χ)) w from
      rayHeckeCountingFunction_order_eq hn _ (hNe hhi),
    show analyticOrderNatAt g.toFun w = analyticOrderNatAt (rayHeckeContinuation hm χ) w from
      rayHeckeCountingFunction_order_eq hm χ (hNe hhi)]
  exact (rayHecke_lift_same_orders K hm hn hmn χ hlo (hNe hhi)).2

/-- The ideal in the ring of integers generated by a rational integer. -/
def integerRayModulus (q : ℕ) : Ideal (𝓞 K) :=
  Ideal.span {(q : 𝓞 K)}

theorem integerRayModulus_ne_bot {q : ℕ} (hq : 0 < q) :
    integerRayModulus K q ≠ ⊥ := by
  rw [integerRayModulus, ne_eq, Ideal.span_singleton_eq_bot]
  exact Nat.cast_ne_zero.mpr hq.ne'

theorem rayModulus_dvd_integer_of_absNorm_dvd
    {m : Ideal (𝓞 K)} {q : ℕ} (hq : m.absNorm ∣ q) :
    m ∣ integerRayModulus K q := by
  obtain ⟨d, rfl⟩ := hq
  rw [Ideal.dvd_iff_le, integerRayModulus, Ideal.span_singleton_le_iff_mem, Nat.cast_mul]
  rw [mul_comm]
  exact m.mul_mem_left _ (Ideal.absNorm_mem m)

/-- One positive integer modulus is divisible by every given ideal modulus. -/
theorem rayModuli_have_common_integer_modulus
    {ι : Type*} [Fintype ι] (m : ι → Ideal (𝓞 K)) (hm : ∀ i, m i ≠ ⊥) :
    ∃ q : ℕ, 0 < q ∧ ∀ i, m i ∣ integerRayModulus K q := by
  classical
  refine ⟨∏ i, (m i).absNorm, Finset.prod_pos fun i _ ↦ ?_, fun i ↦ ?_⟩
  · exact Nat.pos_of_ne_zero (fun h ↦ hm i (Ideal.absNorm_eq_zero_iff.mp h))
  · exact rayModulus_dvd_integer_of_absNorm_dvd K
      (Finset.dvd_prod_of_mem (fun j ↦ (m j).absNorm) (Finset.mem_univ i))

theorem rayHecke_family_same_orders_at_integer_modulus
    {ι : Type*} [Fintype ι] (m : ι → Ideal (𝓞 K)) (hm : ∀ i, m i ≠ ⊥)
    (χ : ∀ i, RayClassCharacter K (m i)) :
    ∃ (q : ℕ) (hq : 0 < q) (ψ : ι → RayClassCharacter K (integerRayModulus K q)),
      ∀ (i : ι) (w : ℂ), 0 < w.re → w ≠ 1 →
        (rayHeckeContinuation (integerRayModulus_ne_bot K hq) (ψ i) w = 0 ↔
          rayHeckeContinuation (hm i) (χ i) w = 0) ∧
        analyticOrderNatAt (rayHeckeContinuation (integerRayModulus_ne_bot K hq) (ψ i)) w =
          analyticOrderNatAt (rayHeckeContinuation (hm i) (χ i)) w := by
  obtain ⟨q, hq, hdvd⟩ := rayModuli_have_common_integer_modulus K m hm
  exact ⟨q, hq, fun i ↦ liftCharacter (hdvd i) (χ i), fun i _ hw hw₁ ↦
    rayHecke_lift_same_orders K (hm i) (integerRayModulus_ne_bot K hq) (hdvd i) (χ i) hw hw₁⟩

/-- A divisibility-cofinal family suffices for all ray nonvanishing tests
on any specified subset of the right half-plane away from one. -/
theorem rayHecke_nonvanishing_iff_cofinal_moduli
    {ι : Type*} (n : ι → Ideal (𝓞 K)) (hn : ∀ i, n i ≠ ⊥)
    (hCofinal : ∀ m : Ideal (𝓞 K), m ≠ ⊥ → ∃ i, m ∣ n i)
    (P : ℂ → Prop) (hP : ∀ w, P w → 0 < w.re ∧ w ≠ 1) :
    (∀ (m : Ideal (𝓞 K)) (hm : m ≠ ⊥) (χ : RayClassCharacter K m), ∀ w, P w →
      rayHeckeContinuation hm χ w ≠ 0) ↔
    ∀ (i : ι) (ψ : RayClassCharacter K (n i)), ∀ w, P w →
      rayHeckeContinuation (hn i) ψ w ≠ 0 := by
  constructor
  · exact fun h i ↦ h (n i) (hn i)
  · intro h m hm χ w hw hz
    obtain ⟨i, hi⟩ := hCofinal m hm
    obtain ⟨hre, hne⟩ := hP w hw
    exact h i (liftCharacter hi χ) w hw
      ((rayHecke_lift_same_orders K hm (hn i) hi χ hre hne).1.mpr hz)

theorem rayModulus_dvd_factorial_of_absNorm_le
    {m : Ideal (𝓞 K)} (hm : m ≠ ⊥) {n : ℕ} (hle : m.absNorm ≤ n) :
    m ∣ integerRayModulus K n.factorial :=
  rayModulus_dvd_integer_of_absNorm_dvd K
    (Nat.dvd_factorial (Nat.pos_of_ne_zero (fun h ↦ hm (Ideal.absNorm_eq_zero_iff.mp h))) hle)

/-- The all-field band may be tested using only integer factorial moduli. -/
theorem allDedekindRH_iff_galois_twelfthRoot_factorial_band :
    (∀ (K : Type) [Field K] [NumberField K], DedekindZetaRH K) ↔
      ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L],
        (∃ ζ : L, IsPrimitiveRoot ζ 12) →
        ∀ (n : ℕ) (χ : RayClassCharacter L (integerRayModulus L n.factorial)) (w : ℂ),
          1 / 2 < w.re → w.re ≤ 7 / 8 → 0 ≤ w.im →
          rayHeckeContinuation (integerRayModulus_ne_bot L (Nat.factorial_pos n)) χ w ≠ 0 := by
  constructor
  · intro h L _ _ _ _ n χ w hlo hhi _
    exact allDedekindRH_iff_rayHecke_seven_eighths_band.mp h L _
      (integerRayModulus_ne_bot L (Nat.factorial_pos n)) χ w hlo hhi
  · intro h
    refine allDedekindRH_iff_galois_twelfthRoot_primitive_band.mpr ?_
    intro L _ _ _ hRoot m hm χ _ w hlo hhi hIm hz
    have hdvd := rayModulus_dvd_factorial_of_absNorm_le L hm (le_refl m.absNorm)
    have hne : w ≠ 1 := by
      rintro rfl
      norm_num at hhi
    exact h L hRoot m.absNorm (liftCharacter hdvd χ) w hlo hhi hIm
      ((rayHecke_lift_same_orders L hm
        (integerRayModulus_ne_bot L (Nat.factorial_pos _)) hdvd χ (by linarith) hne).1.mpr hz)

#check @rayHecke_family_same_orders_at_integer_modulus
#check @allDedekindRH_iff_galois_twelfthRoot_factorial_band
#print axioms rayHeckeContinuation_lift_eq_mul_euler
#print axioms rayHecke_lift_same_orders
#print axioms rayHecke_lift_same_counts
#print axioms rayModuli_have_common_integer_modulus
#print axioms rayHecke_family_same_orders_at_integer_modulus
#print axioms rayHecke_nonvanishing_iff_cofinal_moduli
#print axioms allDedekindRH_iff_galois_twelfthRoot_factorial_band

end
end FieldTarget
