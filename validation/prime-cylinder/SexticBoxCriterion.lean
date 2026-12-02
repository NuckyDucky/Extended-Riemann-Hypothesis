import DyadicPrimeBox
import Discriminant23OrderedSpectrum

/-! Put the power-of-two transport on the actual two-cutoff sextic score.
The arithmetic bound uses the original rational-prime weights. -/

namespace SexticPrimeBox

open ArtinPrimitiveRootsConjecture FieldTarget Finset NumberField RampPrimeWindow Set
open SuperZetaResearch.Discriminant23SplitMass

noncomputable section

local notation "F23" => (discriminant23QuadraticSubfield : Type)
local notation "L23" => Discriminant23GaloisField

def tentBox (x : ℝ) : Finset ℕ :=
  relativeGoodSplitPrimes F23 L23 ⌊2 * x⌋₊

def taggedTentScore {G : Type*} [Monoid G] [DecidableEq G] {n : ℕ}
    (x : ℝ) (σ : ℕ → G) (tag : ℕ → (ZMod (2 ^ (n + 1)))ˣ) : ℝ :=
  weightedBox (tentBox x) (fun p => σ p ^ orderOf (tag p))
    (fun p => twoCutoffWeight (x / p) * Real.log p)

theorem taggedTentScore_eq {G : Type*} [Monoid G] [DecidableEq G] {n : ℕ}
    (x : ℝ) (σ : ℕ → G) (tag : ℕ → (ZMod (2 ^ (n + 1)))ˣ)
    (hσ : ∀ p ∈ tentBox x, σ p ^ 3 = 1)
    (hclass : ∀ p ∈ tentBox x, σ p = 1 ↔ rationalPrimeSplitsCompletely L23 p) :
    taggedTentScore x σ tag = classBasePrimeMass x - 3 * classCompleteSplitMass x := by
  classical
  unfold taggedTentScore
  rw [weightedBox_at_dyadic_tag_orders (tentBox x) σ _ tag hσ]
  change weightedBox (tentBox x) σ _ =
    twoCutoffPrimeMass (tentBox x) x - 3 *
      twoCutoffPrimeMass ((tentBox x).filter (rationalPrimeSplitsCompletely L23)) x
  simp only [weightedBox, twoCutoffPrimeMass, sum_filter, mul_sum, ← sum_sub_distrib]
  apply sum_congr rfl
  intro p hp
  by_cases h : rationalPrimeSplitsCompletely L23 p
  · rw [ite_eq_left h, cubicWeight, ite_eq_left ((hclass p hp).mpr h)]
    push_cast
    ring
  · rw [ite_eq_right h, cubicWeight, ite_eq_right (fun he => h ((hclass p hp).mp he))]
    simp

/-- A single positive determinant magnitude with the selected local
divisibilities and the stated size budget bounds the tagged score. -/
theorem taggedTentScore_le_of_rounded_product_dvd {G : Type*} [Monoid G] [DecidableEq G]
    {n : ℕ} (x : ℝ) (σ : ℕ → G) (tag : ℕ → (ZMod (2 ^ (n + 1)))ˣ)
    (hσ : ∀ p ∈ tentBox x, σ p ^ 3 = 1)
    (hclass : ∀ p ∈ tentBox x, σ p = 1 ↔ rationalPrimeSplitsCompletely L23 p)
    {a D : ℕ} {error : ℝ} (hD : 0 < D)
    (hdiv : (∏ p ∈ relativeGoodNonsplitPrimes F23 L23 ⌊2 * x⌋₊,
      p ^ ⌊(a : ℝ) * twoCutoffWeight (x / p)⌋₊) ∣ D)
    (hsize : Real.log D ≤ (a : ℝ) * ((2 / 3) * classBasePrimeMass x) + error) :
    (a : ℝ) * taggedTentScore x σ tag ≤
      3 * (error + ∑ p ∈ relativeGoodNonsplitPrimes F23 L23 ⌊2 * x⌋₊, Real.log p) := by
  classical
  let s := relativeGoodNonsplitPrimes F23 L23 ⌊2 * x⌋₊
  have hs (p : ℕ) (hp : p ∈ s) : 0 < p :=
    (mem_filter.mp (mem_filter.mp hp).1).2.1.1.pos
  have hparts : classCompleteSplitMass x + twoCutoffPrimeMass s x = classBasePrimeMass x := by
    unfold classCompleteSplitMass classBasePrimeMass twoCutoffPrimeMass s relativeGoodNonsplitPrimes
    exact sum_filter_add_sum_filter_not (tentBox x) (rationalPrimeSplitsCompletely L23)
      (fun p => twoCutoffWeight (x / p) * Real.log p)
  have hmass : (a : ℝ) * twoCutoffPrimeMass s x ≤ Real.log D + ∑ p ∈ s, Real.log p :=
    log_weighted_sum_le_of_rounded_product_dvd s (fun p => twoCutoffWeight (x / p)) hs hD hdiv
  rw [taggedTentScore_eq x σ tag hσ hclass]
  change _ ≤ 3 * (error + ∑ p ∈ s, Real.log p)
  nlinarith only [hmass, hsize, congrArg (fun v : ℝ => (a : ℝ) * v) hparts]

theorem sexticRH_of_mod23_and_taggedTentUpper {G : Type*} [Monoid G] [DecidableEq G]
    (size : ℝ → ℕ) (σ : ℕ → G) (tag : (x : ℝ) → ℕ → (ZMod (2 ^ (size x + 1)))ˣ)
    (hσ : ∀ x p, p ∈ tentBox x → σ p ^ 3 = 1)
    (hclass : ∀ x p, p ∈ tentBox x → (σ p = 1 ↔ rationalPrimeSplitsCompletely L23 p))
    (hD : ∀ χ : DirichletCharacter ℂ 23, StripZerosOnLine χ.LFunction)
    (hbound : ∀ ε : ℝ, 0 < ε → ∃ δ > 0, ∃ C > 0, ∀ U₀ : ℝ, ∃ U ≥ U₀,
      ∀ u ∈ Icc U ((1 + δ) * U),
        taggedTentScore (Real.exp u) σ (tag (Real.exp u)) ≤
          C * Real.exp ((1 / 2 + ε) * u)) :
    DedekindZetaRH L23 := by
  apply discriminant23RH_of_mod23_and_completeSplitMassLower hD
  intro ε hε
  obtain ⟨δ, hδ, C, hC, hwin⟩ := hbound ε hε
  refine ⟨δ, hδ, C / 3, by positivity, fun U₀ => ?_⟩
  obtain ⟨U, hU, h⟩ := hwin U₀
  refine ⟨U, hU, fun u hu => ?_⟩
  have hb := h u hu
  rw [taggedTentScore_eq _ _ _ (hσ _) (hclass _)] at hb
  linarith only [hb]

end
end SexticPrimeBox

#print axioms SexticPrimeBox.taggedTentScore_eq
#print axioms SexticPrimeBox.taggedTentScore_le_of_rounded_product_dvd
#print axioms SexticPrimeBox.sexticRH_of_mod23_and_taggedTentUpper
