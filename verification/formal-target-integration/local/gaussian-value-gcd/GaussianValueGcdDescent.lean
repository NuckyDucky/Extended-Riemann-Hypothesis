import GaussianNormWitnessCells
import NonCMFieldDescent
import TenthPassERHLinked

namespace FieldTarget
open ArtinPrimitiveRootsConjecture DyadicPrimeWindow
open scoped NumberField
open private commutator_fixedField_isAbelian from DedekindSolvableQuotient
open private prime_not_dvd_discr_of_late_cell from DedekindRelativeNonsplitArea
open private completelySplitPrimesInCell from DedekindRelativeNonsplitArea

/-- The two replayed arithmetic and assembly theorems compose at the supplied endpoint. -/
theorem supplied_erh_of_galois_value_gcd_areas
    (h : ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L],
      ∃ θ : 𝓞 L, 0 < RingOfIntegers.exponent θ ∧ CofinalPositiveCellArea (galoisValueGcdScore L θ)) :
    ExtendedRiemannHypothesis.Statement :=
  NinthPass.supplied_erh_iff_all_field_rh.mpr
    (fun K _ _ ↦ backward_all_fields_of_galois_value_gcd_areas K h)

/-- It suffices to supply the scalar cell budget on the original restricted overfields. -/
theorem supplied_erh_of_twelfth_root_sextic_value_gcd_areas
    (h : ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L],
      (∃ ζ : L, IsPrimitiveRoot ζ 12) → (Discriminant23GaloisField →ₐ[ℚ] L) →
      ∃ θ : 𝓞 L, 0 < RingOfIntegers.exponent θ ∧ CofinalPositiveCellArea (galoisValueGcdScore L θ)) :
    ExtendedRiemannHypothesis.Statement := by
  apply NinthPass.supplied_erh_iff_all_field_rh.mpr
  intro K _ _
  apply allRH_of_twelfth_root_sextic_overfield_area _ K
  intro L _ _ _ root embedding
  obtain ⟨θ,hθ,ha⟩ := h L root embedding
  exact (backward_galois_value_gcd_area_iff L θ hθ).mp ha

section Relative

variable (K L : Type*) [Field K] [NumberField K] [Field L] [NumberField L]

/-- The integer baselines cancel. The lower field's weighted log GCD has the positive sign. -/
noncomputable def relativeValueGcdScore (θK : 𝓞 K) (θL : 𝓞 L) (m : ℕ) : ℝ :=
    (Module.finrank ℚ K : ℝ) * Real.log (cellValueGcd (minpoly ℤ θK) m : ℝ) -
    (Module.finrank ℚ L : ℝ) * Real.log (cellValueGcd (minpoly ℤ θL) m : ℝ)

private theorem value_gcd_eq_split_product (F : Type*) [Field F] [NumberField F] [IsGalois ℚ F]
    (θ : 𝓞 F) (hθ : 0 < RingOfIntegers.exponent θ) {m : ℕ} (h4 : 4 ≤ m)
    (he : 2 * RingOfIntegers.exponent θ ≤ m) (hD : 2 * (NumberField.discr F).natAbs ≤ m) :
    cellValueGcd (minpoly ℤ θ) m = galoisSplitCellProduct F m :=
  Nat.pow_left_injective Module.finrank_pos.ne'
    ((backward_galois_quotient_eq_value_gcd_power F θ hθ he h4 hD).symm.trans
      (backward_galois_quotient_eq_split_power F θ hθ he h4 hD))

open scoped Classical in
/-- The relative integer factor is exactly the product over the prime set used
by the historical relative nonsplit mass. -/
theorem relative_value_gcd_quotient_eq_prime_product [Algebra K L] [IsGalois ℚ K] [IsGalois ℚ L]
    (θK : 𝓞 K) (θL : 𝓞 L) (hk : 0 < RingOfIntegers.exponent θK)
    (hl : 0 < RingOfIntegers.exponent θL) {m : ℕ} (h4 : 4 ≤ m)
    (heK : 2 * RingOfIntegers.exponent θK ≤ m) (heL : 2 * RingOfIntegers.exponent θL ≤ m)
    (hDK : 2 * (NumberField.discr K).natAbs ≤ m) (hDL : 2 * (NumberField.discr L).natAbs ≤ m) :
    cellValueGcd (minpoly ℤ θK) m / cellValueGcd (minpoly ℤ θL) m =
      ∏ p ∈ (((cellIndices m).filter Nat.Prime).filter (rationalPrimeSplitsCompletely K)).filter
        (fun p ↦ ¬ rationalPrimeSplitsCompletely L p), p := by
  classical
  let sK := completelySplitPrimesInCell K m
  let sL := completelySplitPrimesInCell L m
  have hfilter : sK.filter (rationalPrimeSplitsCompletely L) = sL := by
    ext p
    simp only [sK, sL, completelySplitPrimesInCell, Finset.mem_filter]
    constructor
    · rintro ⟨⟨hp, _⟩, hL⟩
      exact ⟨hp, hL⟩
    · rintro ⟨⟨hc, hp⟩, hL⟩
      exact ⟨⟨⟨hc, hp⟩, rationalPrimeSplitsCompletely_of_tower K L hp
        (prime_not_dvd_discr_of_late_cell K hDK hc) (prime_not_dvd_discr_of_late_cell L hDL hc) hL⟩, hL⟩
  have hpart := Finset.prod_filter_mul_prod_filter_not sK (rationalPrimeSplitsCompletely L) (fun p ↦ p)
  rw [hfilter] at hpart
  have hpos : 0 < ∏ p ∈ sL, p := Finset.prod_pos (fun p hp ↦
    (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2.pos)
  rw [value_gcd_eq_split_product K θK hk h4 heK hDK, value_gcd_eq_split_product L θL hl h4 heL hDL]
  change (∏ p ∈ sK, p) / (∏ p ∈ sL, p) = _
  rw [← hpart, Nat.mul_div_cancel_left _ hpos]
  exact Finset.prod_congr (by ext p; simp only [sK, completelySplitPrimesInCell, Finset.mem_filter])
    (fun _ _ ↦ rfl)

/-- Recover the exact historical relative nonsplit mass from one log of an integer. -/
theorem relative_nonsplit_mass_eq_log_value_gcd_quotient [Algebra K L] [IsGalois ℚ K] [IsGalois ℚ L]
    (θK : 𝓞 K) (θL : 𝓞 L) (hk : 0 < RingOfIntegers.exponent θK)
    (hl : 0 < RingOfIntegers.exponent θL) {m : ℕ} (h4 : 4 ≤ m)
    (heK : 2 * RingOfIntegers.exponent θK ≤ m) (heL : 2 * RingOfIntegers.exponent θL ≤ m)
    (hDK : 2 * (NumberField.discr K).natAbs ≤ m) (hDL : 2 * (NumberField.discr L).natAbs ≤ m) :
    relativeNonsplitPrimeCellMass K L m =
      Real.log ((cellValueGcd (minpoly ℤ θK) m / cellValueGcd (minpoly ℤ θL) m : ℕ) : ℝ) := by
  classical
  rw [relative_value_gcd_quotient_eq_prime_product K L θK θL hk hl h4 heK heL hDK hDL, Nat.cast_prod]
  unfold relativeNonsplitPrimeCellMass
  exact (Real.log_prod (fun p hp ↦ Nat.cast_ne_zero.mpr
    (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1).2.ne_zero)).symm

/-- The upper scalar divides the lower one. -/
theorem value_gcd_dvd_of_galois_tower [Algebra K L] [IsGalois ℚ K] [IsGalois ℚ L]
    (θK : 𝓞 K) (θL : 𝓞 L) (hk : 0 < RingOfIntegers.exponent θK)
    (hl : 0 < RingOfIntegers.exponent θL) {m : ℕ} (h4 : 4 ≤ m)
    (heK : 2 * RingOfIntegers.exponent θK ≤ m) (heL : 2 * RingOfIntegers.exponent θL ≤ m)
    (hDK : 2 * (NumberField.discr K).natAbs ≤ m) (hDL : 2 * (NumberField.discr L).natAbs ≤ m) :
    cellValueGcd (minpoly ℤ θL) m ∣ cellValueGcd (minpoly ℤ θK) m := by
  classical
  rw [value_gcd_eq_split_product K θK hk h4 heK hDK, value_gcd_eq_split_product L θL hl h4 heL hDL]
  apply Finset.prod_dvd_prod_of_subset
  intro p hp
  obtain ⟨hcell, hsplit⟩ := Finset.mem_filter.mp hp
  obtain ⟨hc, hprime⟩ := Finset.mem_filter.mp hcell
  exact Finset.mem_filter.mpr ⟨hcell, rationalPrimeSplitsCompletely_of_tower K L hprime
    (prime_not_dvd_discr_of_late_cell K hDK hc) (prime_not_dvd_discr_of_late_cell L hDL hc) hsplit⟩

theorem relative_value_gcd_exact_factor [Algebra K L] [IsGalois ℚ K] [IsGalois ℚ L]
    (θK : 𝓞 K) (θL : 𝓞 L) (hk : 0 < RingOfIntegers.exponent θK)
    (hl : 0 < RingOfIntegers.exponent θL) {m : ℕ} (h4 : 4 ≤ m)
    (heK : 2 * RingOfIntegers.exponent θK ≤ m) (heL : 2 * RingOfIntegers.exponent θL ≤ m)
    (hDK : 2 * (NumberField.discr K).natAbs ≤ m) (hDL : 2 * (NumberField.discr L).natAbs ≤ m) :
    ∃ r : ℕ, 0 < r ∧ cellValueGcd (minpoly ℤ θK) m = cellValueGcd (minpoly ℤ θL) m * r ∧
      relativeValueGcdScore K L θK θL m = (Module.finrank ℚ K : ℝ) * Real.log (r : ℝ) -
        ((Module.finrank ℚ L : ℝ) - (Module.finrank ℚ K : ℝ)) * Real.log (cellValueGcd (minpoly ℤ θL) m : ℝ) := by
  obtain ⟨r,hr⟩ := value_gcd_dvd_of_galois_tower K L θK θL hk hl h4 heK heL hDK hDL
  have pos (f : Polynomial ℤ) : 0 < cellValueGcd f m := Nat.gcd_pos_of_pos_left _
    (Finset.prod_pos (fun _ hp ↦ (Finset.mem_filter.mp hp).2.pos))
  have hr0 : r ≠ 0 := fun hz ↦ (pos (minpoly ℤ θK)).ne' (by rw [hr, hz, mul_zero])
  refine ⟨r, Nat.pos_of_ne_zero hr0, hr, ?_⟩
  rw [relativeValueGcdScore, hr, Nat.cast_mul, Real.log_mul
    (Nat.cast_ne_zero.mpr (pos (minpoly ℤ θL)).ne') (Nat.cast_ne_zero.mpr hr0)]
  ring

private theorem signed_lattice_congruence {r s : ℤ} (hc : IsCoprime r s) :
    ∃ t : ℤ, r ∣ t + 1 ∧ s ∣ t - 1 ∧
      ∀ a b : ℤ, r * s ∣ a - t * b ↔ r ∣ a + b ∧ s ∣ a - b := by
  obtain ⟨u, v, huv⟩ := hc
  let t := u * r - v * s
  have hr : r ∣ t + 1 := ⟨2 * u, by dsimp [t]; linear_combination -huv⟩
  have hs : s ∣ t - 1 := ⟨-2 * v, by dsimp [t]; linear_combination huv⟩
  refine ⟨t, hr, hs, ?_⟩
  intro a b
  have hrb : r ∣ (t + 1) * b := dvd_mul_of_dvd_left hr b
  have hsb : s ∣ (t - 1) * b := dvd_mul_of_dvd_left hs b
  have er : r ∣ a + b ↔ r ∣ a - t * b := by
    rw [show a + b = (a - t * b) + (t + 1) * b by ring, dvd_add_left hrb]
  have es : s ∣ a - b ↔ s ∣ a - t * b := by
    rw [show a - b = (a - t * b) + (t - 1) * b by ring, dvd_add_left hsb]
  rw [er, es]
  exact ⟨fun h ↦ ⟨(dvd_mul_right r s).trans h, (dvd_mul_left s r).trans h⟩,
    fun ⟨h₁, h₂⟩ ↦ IsCoprime.mul_dvd ⟨u, v, huv⟩ h₁ h₂⟩

/-- One integer congruence reads the lower-only and upper split factors in the
sum and difference coordinates on every sufficiently late Galois tower cell. -/
theorem relative_value_gcd_lattice_congruence [Algebra K L] [IsGalois ℚ K] [IsGalois ℚ L]
    (θK : 𝓞 K) (θL : 𝓞 L) (hk : 0 < RingOfIntegers.exponent θK)
    (hl : 0 < RingOfIntegers.exponent θL) {m : ℕ} (h4 : 4 ≤ m)
    (heK : 2 * RingOfIntegers.exponent θK ≤ m) (heL : 2 * RingOfIntegers.exponent θL ≤ m)
    (hDK : 2 * (NumberField.discr K).natAbs ≤ m) (hDL : 2 * (NumberField.discr L).natAbs ≤ m) :
    let s := cellValueGcd (minpoly ℤ θL) m
    let r := cellValueGcd (minpoly ℤ θK) m / s
    ∃ t : ℤ, (r : ℤ) ∣ t + 1 ∧ (s : ℤ) ∣ t - 1 ∧ ∀ a b : ℤ,
      (cellValueGcd (minpoly ℤ θK) m : ℤ) ∣ a - t * b ↔ (r : ℤ) ∣ a + b ∧ (s : ℤ) ∣ a - b := by
  dsimp only
  let s := cellValueGcd (minpoly ℤ θL) m
  obtain ⟨r, _, heq, _⟩ := relative_value_gcd_exact_factor K L θK θL hk hl h4 heK heL hDK hDL
  have hs : 0 < s := Nat.gcd_pos_of_pos_left _ (Finset.prod_pos fun _ hp ↦ (Finset.mem_filter.mp hp).2.pos)
  have hsq : Squarefree (s * r) := by
    rw [← heq, value_gcd_eq_split_product K θK hk h4 heK hDK]
    exact backward_split_cell_product_squarefree K m
  have hc : IsCoprime (r : ℤ) (s : ℤ) := Int.isCoprime_iff_nat_coprime.mpr
    (by simpa only [Int.natAbs_natCast] using (Nat.coprime_of_squarefree_mul hsq).symm)
  rw [heq, Nat.mul_div_cancel_left _ hs, Nat.cast_mul]
  simpa only [mul_comm (r : ℤ) (s : ℤ)] using signed_lattice_congruence hc

private theorem cell_value_gcd_odd (f : Polynomial ℤ) {m : ℕ} (h4 : 4 ≤ m) : Odd (cellValueGcd f m) := by
  apply Odd.of_dvd_nat _ (Nat.gcd_dvd_left _ _)
  apply Finset.prod_induction (fun p : ℕ ↦ p) Odd (fun _ _ ↦ Odd.mul) odd_one
  intro p hp
  obtain ⟨hc, prime⟩ := Finset.mem_filter.mp hp
  have := (Finset.mem_filter.mp hc).2
  exact prime.odd_of_ne_two (by omega)

/-- The lower-only product is the attained minimum of |a+b| over the
nonzero sum coordinates in this tower's congruence lattice. -/
theorem relative_value_gcd_lattice_attains_minimum_sum [Algebra K L] [IsGalois ℚ K] [IsGalois ℚ L]
    (θK : 𝓞 K) (θL : 𝓞 L) (hk : 0 < RingOfIntegers.exponent θK)
    (hl : 0 < RingOfIntegers.exponent θL) {m : ℕ} (h4 : 4 ≤ m)
    (heK : 2 * RingOfIntegers.exponent θK ≤ m) (heL : 2 * RingOfIntegers.exponent θL ≤ m)
    (hDK : 2 * (NumberField.discr K).natAbs ≤ m) (hDL : 2 * (NumberField.discr L).natAbs ≤ m) :
    let s := cellValueGcd (minpoly ℤ θL) m
    let r := cellValueGcd (minpoly ℤ θK) m / s
    ∃ t a b : ℤ, (∀ x y : ℤ, (cellValueGcd (minpoly ℤ θK) m : ℤ) ∣ x - t * y ↔
        (r : ℤ) ∣ x + y ∧ (s : ℤ) ∣ x - y) ∧
      (cellValueGcd (minpoly ℤ θK) m : ℤ) ∣ a - t * b ∧ a + b = (r : ℤ) ∧
      a - b = (s : ℤ) ∧ a + b ≠ 0 ∧ ∀ x y : ℤ,
        (cellValueGcd (minpoly ℤ θK) m : ℤ) ∣ x - t * y → x + y ≠ 0 → r ≤ (x + y).natAbs := by
  dsimp only
  let s := cellValueGcd (minpoly ℤ θL) m
  let r := cellValueGcd (minpoly ℤ θK) m / s
  obtain ⟨t, _, _, ht⟩ := relative_value_gcd_lattice_congruence K L θK θL hk hl h4 heK heL hDK hDL
  have hdiv := value_gcd_dvd_of_galois_tower K L θK θL hk hl h4 heK heL hDK hDL
  have hr : Odd r := (cell_value_gcd_odd (minpoly ℤ θK) h4).of_dvd_nat ⟨s, (Nat.div_mul_cancel hdiv).symm⟩
  have hs : Odd s := cell_value_gcd_odd (minpoly ℤ θL) h4
  obtain ⟨u, hu⟩ : Odd (r : ℤ) := hr.natCast
  obtain ⟨v, hv⟩ : Odd (s : ℤ) := hs.natCast
  let a := u + v + 1
  let b := u - v
  have ha : a + b = (r : ℤ) := by dsimp [a, b]; linarith only [hu]
  have hb : a - b = (s : ℤ) := by dsimp [a, b]; linarith only [hv]
  refine ⟨t, a, b, ht, (ht a b).mpr ?_, ha, hb, ?_, ?_⟩
  · rw [ha, hb]
    exact ⟨dvd_rfl, dvd_rfl⟩
  · rw [ha]
    omega
  · intro x y hxy hn
    exact Nat.le_of_dvd (Int.natAbs_pos.mpr hn)
      (by simpa only [Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr ((ht x y).mp hxy).1)

/-- A nonzero lattice coordinate divisible by the lower-only factor gives
an upper bound in the direction required by the relative receiver. -/
theorem relative_value_gcd_upper_of_divisible_coordinate [Algebra K L] [IsGalois ℚ K] [IsGalois ℚ L]
    (θK : 𝓞 K) (θL : 𝓞 L) (hk : 0 < RingOfIntegers.exponent θK)
    (hl : 0 < RingOfIntegers.exponent θL) {m : ℕ} (h4 : 4 ≤ m)
    (heK : 2 * RingOfIntegers.exponent θK ≤ m) (heL : 2 * RingOfIntegers.exponent θL ≤ m)
    (hDK : 2 * (NumberField.discr K).natAbs ≤ m) (hDL : 2 * (NumberField.discr L).natAbs ≤ m)
    (w : ℤ) (hw : w ≠ 0)
    (hdiv : (cellValueGcd (minpoly ℤ θK) m / cellValueGcd (minpoly ℤ θL) m) ∣ w.natAbs)
    (E : ℝ) (hsize : (Module.finrank ℚ K : ℝ) * Real.log (w.natAbs : ℝ) ≤
      ((Module.finrank ℚ L : ℝ) - (Module.finrank ℚ K : ℝ)) * Real.log (cellValueGcd (minpoly ℤ θL) m : ℝ) + E) :
    relativeValueGcdScore K L θK θL m ≤ E := by
  obtain ⟨r,hr,heq,hscore⟩ := relative_value_gcd_exact_factor K L θK θL hk hl h4 heK heL hDK hDL
  have hpos : 0 < cellValueGcd (minpoly ℤ θL) m := Nat.gcd_pos_of_pos_left _
    (Finset.prod_pos (fun _ hp ↦ (Finset.mem_filter.mp hp).2.pos))
  rw [heq, Nat.mul_div_cancel_left _ hpos] at hdiv
  have hle := mul_le_mul_of_nonneg_left (Real.log_le_log (Nat.cast_pos.mpr hr)
    (Nat.cast_le.mpr (Nat.le_of_dvd (Int.natAbs_pos.mpr hw) hdiv))) (by positivity : 0 ≤ (Module.finrank ℚ K : ℝ))
  linarith only [hscore, hle, hsize]

private theorem gcd_score_eq_split (F : Type*) [Field F] [NumberField F] [IsGalois ℚ F]
    (θ : 𝓞 F) (hθ : 0 < RingOfIntegers.exponent θ) {m : ℕ} (h4 : 4 ≤ m)
    (he : 2 * RingOfIntegers.exponent θ ≤ m) (hD : 2 * (NumberField.discr F).natAbs ≤ m) :
    galoisValueGcdScore F θ m = centeredSplitPrimeCellScore F m := by
  rw [← backward_historical_split_cell F hD, backward_historical_quotient_cell F θ hθ he h4,
    backward_galois_quotient_eq_value_gcd_power F θ hθ he h4 hD, Nat.cast_pow, Real.log_pow]
  rfl

theorem relative_value_gcd_area_iff [Algebra K L] [IsGalois ℚ K] [IsGalois ℚ L]
    (θK : 𝓞 K) (θL : 𝓞 L) (hk : 0 < RingOfIntegers.exponent θK)
    (hl : 0 < RingOfIntegers.exponent θL) :
    CofinalPositiveCellArea (relativeValueGcdScore K L θK θL) ↔
      CofinalPositiveCellArea (relativeNonsplitPrimeCellScore K L) := by
  apply cofinalPositiveCellArea_congr
    (M := max 4 (max (max (2 * RingOfIntegers.exponent θK) (2 * (NumberField.discr K).natAbs))
                      (max (2 * RingOfIntegers.exponent θL) (2 * (NumberField.discr L).natAbs))))
  intro m hm
  have hkD : 2 * (NumberField.discr K).natAbs ≤ m := by omega
  have hlD : 2 * (NumberField.discr L).natAbs ≤ m := by omega
  rw [relativeNonsplitPrimeCellScore_eq_splitDifference K L hkD hlD,
      ← gcd_score_eq_split L θL hl (by omega) (by omega) hlD,
      ← gcd_score_eq_split K θK hk (by omega) (by omega) hkD]
  unfold relativeValueGcdScore galoisValueGcdScore
  ring

end Relative

/-- The original relative descent consumes two explicit integer GCD readings on the same cells. -/
theorem supplied_erh_of_twelfth_root_sextic_relative_value_gcd_areas
    (h : ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L],
      (∃ ζ : L, IsPrimitiveRoot ζ 12) → (Discriminant23GaloisField →ₐ[ℚ] L) →
      let B := IntermediateField.fixedField (commutator (L ≃ₐ[ℚ] L))
      ∃ θB : 𝓞 B, 0 < RingOfIntegers.exponent θB ∧ ∃ θL : 𝓞 L, 0 < RingOfIntegers.exponent θL ∧
        CofinalPositiveCellArea (relativeValueGcdScore B L θB θL)) :
    ExtendedRiemannHypothesis.Statement := by
  apply TenthPassJoint.supplied_erh_of_relative_area
  intro L _ _ _ root embedding
  let B := IntermediateField.fixedField (commutator (L ≃ₐ[ℚ] L))
  let : IsAbelianGalois ℚ B := commutator_fixedField_isAbelian ℚ L
  obtain ⟨θB,hB,θL,hL,ha⟩ := h L root embedding
  exact (relative_value_gcd_area_iff B L θB θL hB hL).mp ha

end FieldTarget

#print axioms FieldTarget.supplied_erh_of_galois_value_gcd_areas
#print axioms FieldTarget.supplied_erh_of_twelfth_root_sextic_value_gcd_areas
#print axioms FieldTarget.relative_value_gcd_area_iff
#print axioms FieldTarget.value_gcd_dvd_of_galois_tower
#print axioms FieldTarget.relative_value_gcd_quotient_eq_prime_product
#print axioms FieldTarget.relative_nonsplit_mass_eq_log_value_gcd_quotient
#print axioms FieldTarget.relative_value_gcd_exact_factor
#print axioms FieldTarget.relative_value_gcd_lattice_congruence
#print axioms FieldTarget.relative_value_gcd_lattice_attains_minimum_sum
#print axioms FieldTarget.relative_value_gcd_upper_of_divisible_coordinate
#print axioms FieldTarget.supplied_erh_of_twelfth_root_sextic_relative_value_gcd_areas
