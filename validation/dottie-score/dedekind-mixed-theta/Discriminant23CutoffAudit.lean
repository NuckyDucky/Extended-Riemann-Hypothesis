import Discriminant23CutoffTelescope
import Discriminant23PaintedFrobenius

/-! The modulus-23 obstruction and the exact size condition required to use
the prime-place divisibility witnesses in a sextic cutoff comparison. -/

namespace SuperZetaResearch.Discriminant23SplitMass

open FieldTarget Finset NumberField Polynomial RampPrimeWindow
open scoped ArithmeticFunction.vonMangoldt
open private cubic cubic_monic from Discriminant23FactorialSplitMask
open private classPrimeWeight classPrimeWeight_coeff from Discriminant23ContourWindow

noncomputable section

local notation "F23" => (discriminant23QuadraticSubfield : Type)
local notation "L23" => Discriminant23GaloisField

private theorem cubicRootCount_eq_filter {p : ℕ} [NeZero p] (hp : p.Prime) :
    discriminant23CubicRootCount p = ((univ : Finset (ZMod p)).filter
      (fun a ↦ a^3 - a - 1 = 0)).card := by
  let : Fact p.Prime := ⟨hp⟩
  rw [discriminant23CubicRootCount, dite_eq_left hp]
  congr 1
  ext a
  rw [Finset.mem_filter, Multiset.mem_toFinset, mem_roots (cubic_monic (ZMod p)).ne_zero]
  simp [IsRoot.def, cubic]

/-- These primes share a rational residue even though their Frobenius
actions have distinct numbers of fixed roots. -/
theorem same_mod23_distinct_cubic_root_counts :
    (101 : ℕ).Prime ∧ (193 : ℕ).Prime ∧ 101 % 23 = 193 % 23 ∧
      discriminant23CubicRootCount 101 = 3 ∧ discriminant23CubicRootCount 193 = 0 := by
  have hp : (101 : ℕ).Prime := by decide +kernel
  have hq : (193 : ℕ).Prime := by decide +kernel
  rw [cubicRootCount_eq_filter hp, cubicRootCount_eq_filter hq]
  decide +kernel

theorem not_mod23_determines_cubic_root_count :
    ¬ ∃ f : ℕ → ℕ, ∀ p : ℕ, p.Prime → p ≠ 23 → f (p % 23) = discriminant23CubicRootCount p := by
  rintro ⟨f, hf⟩
  obtain ⟨hp, hq, hSame, hpCount, hqCount⟩ := same_mod23_distinct_cubic_root_counts
  have h101 := hf 101 hp (by decide)
  have h193 := hf 193 hq (by decide)
  rw [hpCount, hSame, h193, hqCount] at h101
  omega

theorem repeated_norm_log_per_layer (N : ℕ) {r : ℕ} (hr : 0 < r) :
    Real.log ((N^r : ℕ) : ℝ) / (r : ℝ) = Real.log (N : ℝ) := by
  rw [Nat.cast_pow, Real.log_pow, mul_comm,
    mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr hr.ne')]

/-- The positive norm and its permitted size at a single prime prefix. -/
def HasClassPrimeNormWitness (n : ℕ) (B : ℝ) : Prop :=
  ∃ r N : ℕ, 0 < r ∧ 0 < N ∧
    (∏ p ∈ relativeGoodNonsplitPrimes F23 L23 n, p)^r ∣ N ∧
    Real.log N / r ≤
      (2 / 3) * (∑ p ∈ relativeGoodSplitPrimes F23 L23 n, Real.log p) + B / 6

/-- If the witness is unrestricted, its existence is exactly the signed
prefix estimate. Choosing the selected prime product itself gives the reverse
implication. -/
theorem classPrimeNormWitness_iff_prefix_le (n : ℕ) (B : ℝ) :
    HasClassPrimeNormWitness n B ↔
      (∑ k ∈ range (n + 1), relativeGoodPrimeScore F23 L23 k) ≤ B := by
  classical
  let : Algebra.IsQuadraticExtension ℚ F23 := ⟨discriminant23QuadraticSubfield_finrank⟩
  constructor
  · rintro ⟨r, N, hr, hN, hDiv, hNorm⟩
    have h := relativeGoodPrimePrefix_le_of_product_dvd F23 L23 n hr hN hDiv
    simp only [discriminant23_galois_field_finrank, discriminant23QuadraticSubfield_finrank,
      Nat.cast_ofNat] at h
    linarith
  · intro h
    let S := relativeGoodNonsplitPrimes F23 L23 n
    let N := ∏ p ∈ S, p
    have hPrime (p : ℕ) (hp : p ∈ S) : p.Prime :=
      (mem_filter.mp (mem_filter.mp hp).1).2.1.1
    have hN : 0 < N := prod_pos fun p hp ↦ (hPrime p hp).pos
    have hLog : Real.log N = ∑ p ∈ S, Real.log p := by
      rw [show (N : ℝ) = ∏ p ∈ S, (p : ℝ) by push_cast [N]; rfl, Real.log_prod]
      exact fun p hp ↦ Nat.cast_ne_zero.mpr (hPrime p hp).ne_zero
    refine ⟨1, N, Nat.one_pos, hN, by simp [N, S], ?_⟩
    rw [Nat.cast_one, div_one, hLog]
    rw [relativeGoodPrimePrefix_eq_nonsplit] at h
    simp only [discriminant23_galois_field_finrank, discriminant23QuadraticSubfield_finrank,
      Nat.cast_ofNat] at h
    dsimp only [S]
    linarith

/-- A common positive norm divisible at the marked primes controls the
actual normalized endpoint drop when its size is bounded relative to the
quadratic split-prime mass. The witnesses may vary with the prefix. -/
theorem classPrimeCutoffDrop_le_of_word_norms {x B : ℝ} (hx : 1 ≤ x)
    (hWord : ∀ n : ℕ, ⌊x⌋₊ ≤ n → n ≤ ⌊2 * x⌋₊ →
      HasClassPrimeNormWitness n B) :
    classPrimeCutoffPotential x - classPrimeCutoffPotential (2 * x) ≤ B / (2 * x) := by
  let f : ℕ → ℝ := fun n ↦ -classPrimeWeight n
  have hxpos : 0 < x := zero_lt_one.trans_le hx
  have hCoeff (k : ℕ) : relativeGoodPrimeScore F23 L23 k = 2 * (Λ k * f k) := by
    rw [relativeGoodPrimeScore_eq_twice_classLogWeight, classPrimeWeight_coeff]
  have hPrefix (n : ℕ) (hlo : ⌊x⌋₊ ≤ n) (hhi : n ≤ ⌊2 * x⌋₊) :
      (∑ k ∈ range (n + 1), Λ k * f k) ≤ B / 2 := by
    have h := (classPrimeNormWitness_iff_prefix_le n B).mp (hWord n hlo hhi)
    simp only [hCoeff, ← mul_sum] at h
    linarith
  have h := twoCutoffRamp_le_of_window_prefix_bound f hx hPrefix
  have hDrop : classPrimeCutoffPotential x - classPrimeCutoffPotential (2 * x) =
      2 * (twoCutoffRamp f x / x) := by
    rw [twoCutoffRamp_div_eq_sub f 0 hxpos]
    unfold classPrimeCutoffPotential f
    ring
  rw [hDrop, ← mul_div_assoc, show B / (2 * x) = (B / 2) / x by rw [div_div]]
  exact div_le_div_of_nonneg_right (by linarith) hxpos.le

/-- In Jaswal's count, translating the top coset by the conjugation label
preserves the complete-splitting test when the Frobenius word keeps its order. -/
theorem ordered_partner_matches_top_iff {G U V : Type*} [Group G] [Group U] [Group V]
    (π : U →* V) (c g : G) (z a t : U) (ht : π t = 1) (j : ℕ) :
    ((c * g^j, z * a^j) * ((1 : G), t)).1 = c ∧
      π (((c * g^j, z * a^j) * ((1 : G), t)).2) = π z ↔
      g^j = 1 ∧ (π a)^j = 1 := by
  simp [map_mul, map_pow, ht]

theorem minus_one_nonsquare_mod23 : ¬ ∃ a : ZMod 23, a^2 = -1 := by decide +kernel

/-- Noncentral conjugation must be applied after taking the Frobenius power.
At depth three a three-cycle returns, but the repeated conjugated step
records a different matrix, which the ordered paint distinguishes. -/
theorem painted_ordered_partner_differs_from_repeated_step :
    ∃ c g : Equiv.Perm (Fin 3), c^2 = 1 ∧ g^3 = 1 ∧ g ≠ 1 ∧
      c * g * c⁻¹ = g⁻¹ ∧
      s3MarkedPaint (c * g^3) = s3MarkedPaint c ∧
      s3MarkedPaint ((c * g)^3) ≠ s3MarkedPaint c := by
  have h : ∃ c g : Equiv.Perm (Fin 3), c^2 = 1 ∧ g^3 = 1 ∧ g ≠ 1 ∧
      c * g * c⁻¹ = g⁻¹ ∧ (c * g)^3 ≠ c := by decide +kernel
  obtain ⟨c, g, hc, hg, hg₁, hcconj, hd⟩ := h
  refine ⟨c, g, hc, hg, hg₁, hcconj, ?_, fun he ↦ hd (s3_markedPaint_injective he)⟩
  rw [hg, mul_one]

#print axioms same_mod23_distinct_cubic_root_counts
#print axioms not_mod23_determines_cubic_root_count
#print axioms repeated_norm_log_per_layer
#print axioms classPrimeNormWitness_iff_prefix_le
#print axioms classPrimeCutoffDrop_le_of_word_norms
#print axioms ordered_partner_matches_top_iff
#print axioms minus_one_nonsquare_mod23
#print axioms painted_ordered_partner_differs_from_repeated_step

end

end SuperZetaResearch.Discriminant23SplitMass
