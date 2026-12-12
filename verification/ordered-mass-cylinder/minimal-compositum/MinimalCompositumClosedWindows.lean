import MinimalCompositumFiniteCells
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Order.LiminfLimsup

namespace FieldTarget.MinimalCompositum

open ArtinPrimitiveRootsConjecture DyadicPrimeWindow Finset Filter
open scoped Classical
open private completelySplitPrimesInCell from DedekindRelativeNonsplitArea
open private clippedLogEndpoint from DyadicCellArea

noncomputable section

/-- Ratio of the lower-only prime product to the square of the common split product. -/
def cellPrimeProductRatio (m : ℕ) : ℝ :=
  let lower := completelySplitPrimesInCell CommutatorField m
  (∏ p ∈ lower.filter (fun p ↦ ¬ rationalPrimeSplitsCompletely Upper p), (p : ℝ)) /
    (∏ p ∈ lower.filter (rationalPrimeSplitsCompletely Upper), (p : ℝ)) ^ 2

private theorem prime_log_product (s : Finset ℕ) (h : ∀ p ∈ s, p.Prime) :
    0 < (∏ p ∈ s, (p : ℝ)) ∧
    Real.log (∏ p ∈ s, (p : ℝ)) = ∑ p ∈ s, Real.log (p : ℝ) := by
  have hp (p : ℕ) (hps : p ∈ s) : (0 : ℝ) < p := Nat.cast_pos.mpr (h p hps).pos
  exact ⟨prod_pos hp, Real.log_prod (fun p hps ↦ (hp p hps).ne')⟩

private theorem ratio_and_score (m : ℕ) :
    0 < cellPrimeProductRatio m ∧ relativeNonsplitPrimeCellScore CommutatorField Upper m =
      8 * Real.log (cellPrimeProductRatio m) := by
  let lower := completelySplitPrimesInCell CommutatorField m
  let r := lower.filter (fun p ↦ ¬ rationalPrimeSplitsCompletely Upper p)
  let s := lower.filter (rationalPrimeSplitsCompletely Upper)
  have hp {p : ℕ} (h : p ∈ lower) : p.Prime := (mem_filter.mp (mem_filter.mp h).1).2
  obtain ⟨hr,hlogr⟩ := prime_log_product r (fun _ h ↦ hp (mem_filter.mp h).1)
  obtain ⟨hs,hlogs⟩ := prime_log_product s (fun _ h ↦ hp (mem_filter.mp h).1)
  have part : (∑ p ∈ s, Real.log (p:ℝ)) + (∑ p ∈ r, Real.log (p:ℝ)) = ∑ p ∈ lower, Real.log (p:ℝ) :=
    sum_filter_add_sum_filter_not lower (rationalPrimeSplitsCompletely Upper) _
  have hB : Module.finrank ℚ CommutatorField = 8 := commutatorEquiv.toLinearEquiv.finrank_eq.trans lower_finrank
  change 0 < (∏ p ∈ r, (p:ℝ)) / (∏ p ∈ s, (p:ℝ))^2 ∧ _
  refine ⟨div_pos hr (pow_pos hs _), ?_⟩
  unfold relativeNonsplitPrimeCellScore
  rw [hB, upper_finrank]
  change (24:ℝ) * (∑ p ∈ r, Real.log (p:ℝ)) - (24-8)*(∑ p ∈ lower, Real.log (p:ℝ)) =
    8*Real.log ((∏ p ∈ r, (p:ℝ)) / (∏ p ∈ s, (p:ℝ))^2)
  rw [Real.log_div hr.ne' (pow_ne_zero _ hs.ne'), Real.log_pow, hlogr, hlogs, ← part]
  push_cast
  ring

/-- This formula includes every historical cell, with both splitting predicates in the common product. -/
theorem relativeNonsplitPrimeCellScore_eq_log_ratio (m : ℕ) :
    relativeNonsplitPrimeCellScore CommutatorField Upper m = 8 * Real.log (cellPrimeProductRatio m) :=
  (ratio_and_score m).2

private theorem mem_of_prime_dvd_prod {s : Finset ℕ} {p : ℕ} (hp : p.Prime)
    (hs : ∀ q ∈ s, q.Prime) (h : p ∣ ∏ q ∈ s, q) : p ∈ s := by
  obtain ⟨q, hq, hdvd⟩ := (hp.prime.dvd_finsetProd_iff id).mp h
  rcases (Nat.dvd_prime (hs q hq)).mp hdvd with heq | heq
  · exact (hp.ne_one heq).elim
  · simpa [heq] using hq

/-- A product of distinct primes cannot equal the square of a disjoint prime product
    unless both products are empty. -/
theorem prod_primes_eq_square_iff {turns fixed : Finset ℕ} (hd : Disjoint turns fixed)
    (ht : ∀ p ∈ turns, p.Prime) (hf : ∀ p ∈ fixed, p.Prime) :
    (∏ p ∈ turns, p) = (∏ p ∈ fixed, p)^2 ↔ turns = ∅ ∧ fixed = ∅ := by
  constructor
  · intro h
    refine ⟨Finset.eq_empty_iff_forall_notMem.mpr ?_, Finset.eq_empty_iff_forall_notMem.mpr ?_⟩
    · intro p hp
      have hdiv : p ∣ (∏ q ∈ fixed, q)^2 := h ▸ Finset.dvd_prod_of_mem id hp
      exact (disjoint_left.mp hd hp) (mem_of_prime_dvd_prod (ht p hp) hf ((ht p hp).dvd_of_dvd_pow hdiv))
    · intro p hp
      have hdiv : p ∣ (∏ q ∈ fixed, q)^2 := dvd_pow (Finset.dvd_prod_of_mem id hp) (by decide)
      rw [← h] at hdiv
      exact (disjoint_left.mp hd (mem_of_prime_dvd_prod (hf p hp) ht hdiv)) hp
  · rintro ⟨rfl, rfl⟩
    simp

/-- The rational primes eligible for the historical minimal-compositum score in cell `m`. -/
def eligibleCellPrimes (m : ℕ) : Finset ℕ := completelySplitPrimesInCell CommutatorField m

private theorem prime_of_mem_eligibleCellPrimes {m p : ℕ} (hp : p ∈ eligibleCellPrimes m) : p.Prime :=
  (mem_filter.mp (mem_filter.mp hp).1).2

/-- A historical minimal-compositum cell has zero score exactly when it has no eligible prime. -/
theorem relativeNonsplitPrimeCellScore_eq_zero_iff_empty (m : ℕ) :
    relativeNonsplitPrimeCellScore CommutatorField Upper m = 0 ↔ eligibleCellPrimes m = ∅ := by
  have hpos := (ratio_and_score m).1
  have hlog : 8 * Real.log (cellPrimeProductRatio m) = 0 ↔ cellPrimeProductRatio m = 1 := by
    constructor
    · intro h
      have hl : Real.log (cellPrimeProductRatio m) = 0 := by linarith
      rcases Real.log_eq_zero.mp hl with h0 | h1 | hneg
      · linarith
      · exact h1
      · linarith
    · intro h
      simp [h]
  rw [relativeNonsplitPrimeCellScore_eq_log_ratio, hlog]
  let lower := eligibleCellPrimes m
  let turns := lower.filter (fun p ↦ ¬ rationalPrimeSplitsCompletely Upper p)
  let fixed := lower.filter (rationalPrimeSplitsCompletely Upper)
  have ht (p) (hp : p ∈ turns) : p.Prime := prime_of_mem_eligibleCellPrimes (mem_filter.mp hp).1
  have hf (p) (hp : p ∈ fixed) : p.Prime := prime_of_mem_eligibleCellPrimes (mem_filter.mp hp).1
  have hd : Disjoint turns fixed := (disjoint_filter_filter_not lower lower _).symm
  have hfpos := (prime_log_product fixed hf).1
  change (∏ p ∈ turns, (p : ℝ)) / (∏ p ∈ fixed, (p : ℝ))^2 = 1 ↔ lower = ∅
  rw [div_eq_iff (pow_ne_zero _ hfpos.ne'), one_mul]
  have hcast : (∏ p ∈ turns, (p : ℝ)) = (∏ p ∈ fixed, (p : ℝ))^2 ↔
      (∏ p ∈ turns, p) = (∏ p ∈ fixed, p)^2 := by
    rw [← Nat.cast_prod (R := ℝ) (fun p : ℕ ↦ p) turns,
      ← Nat.cast_prod (R := ℝ) (fun p : ℕ ↦ p) fixed, ← Nat.cast_pow, Nat.cast_inj]
  rw [hcast, prod_primes_eq_square_iff hd ht hf]
  constructor
  · rintro ⟨ht0, hf0⟩
    have hunion : fixed ∪ turns = lower := filter_union_filter_not_eq _ lower
    simpa [ht0, hf0] using hunion.symm
  · intro h
    simp [fixed, turns, h]

/-- The historical score is eight times total eligible log mass minus twenty-four times fixed log mass. -/
theorem relativeNonsplitPrimeCellScore_eq_fixed_log_mass (m : ℕ) :
    relativeNonsplitPrimeCellScore CommutatorField Upper m =
      8 * (∑ p ∈ eligibleCellPrimes m, Real.log (p : ℝ)) -
        24 * (∑ p ∈ (eligibleCellPrimes m).filter (rationalPrimeSplitsCompletely Upper), Real.log (p : ℝ)) := by
  let lower := eligibleCellPrimes m
  let fixed := lower.filter (rationalPrimeSplitsCompletely Upper)
  let turns := lower.filter (fun p ↦ ¬ rationalPrimeSplitsCompletely Upper p)
  have hB : Module.finrank ℚ CommutatorField = 8 :=
    commutatorEquiv.toLinearEquiv.finrank_eq.trans lower_finrank
  unfold relativeNonsplitPrimeCellScore relativeNonsplitPrimeCellMass
  rw [hB, upper_finrank]
  change (24 : ℝ) * (∑ p ∈ turns, Real.log (p : ℝ)) - (24 - 8) *
    (∑ p ∈ lower, Real.log (p : ℝ)) = _
  have hpart : (∑ p ∈ fixed, Real.log (p : ℝ)) + (∑ p ∈ turns, Real.log (p : ℝ)) =
    ∑ p ∈ lower, Real.log (p : ℝ) := sum_filter_add_sum_filter_not lower _ _
  rw [← hpart]
  ring

/-- The common-split primes never carry exactly one third of eligible log mass in a nonempty cell. -/
theorem fixed_log_share_ne_one_third (m : ℕ) (hm : (eligibleCellPrimes m).Nonempty) :
    (∑ p ∈ (eligibleCellPrimes m).filter (rationalPrimeSplitsCompletely Upper), Real.log (p : ℝ)) /
      (∑ p ∈ eligibleCellPrimes m, Real.log (p : ℝ)) ≠ 1 / 3 := by
  have hpos : 0 < ∑ p ∈ eligibleCellPrimes m, Real.log (p : ℝ) :=
    sum_pos (fun _ hp ↦ (prime_of_mem_eligibleCellPrimes hp).log_pos) hm
  intro heq
  have h := (div_eq_iff hpos.ne').mp heq
  have hz : relativeNonsplitPrimeCellScore CommutatorField Upper m = 0 := by
    rw [relativeNonsplitPrimeCellScore_eq_fixed_log_mass, h]
    ring
  exact hm.ne_empty ((relativeNonsplitPrimeCellScore_eq_zero_iff_empty m).mp hz)

private theorem pos_score (m : ℕ) :
    max (relativeNonsplitPrimeCellScore CommutatorField Upper m) 0 =
      8 * Real.log (max 1 (cellPrimeProductRatio m)) := by
  obtain ⟨hpos,hs⟩ := ratio_and_score m
  rw [hs]
  rcases le_total (cellPrimeProductRatio m) 1 with h | h
  · rw [max_eq_left h, Real.log_one, max_eq_right (mul_nonpos_of_nonneg_of_nonpos
      (by norm_num) (Real.log_nonpos hpos.le h))]
    ring
  · rw [max_eq_right h, max_eq_left (mul_nonneg (by norm_num) (Real.log_nonneg h))]

/-- Exact critical positive area. Each logarithm uses two finite integer prime products. -/
def closedPrimeArea (U V : ℝ) : ℝ :=
  let weight (m : ℕ) := Real.exp (-(max U (min V (Real.log (m:ℝ)))) / 2)
  16 * ∑ m ∈ Ico ⌊Real.exp U⌋₊ ⌈Real.exp V⌉₊,
    Real.log (max 1 (cellPrimeProductRatio m)) * (weight m - weight (m+1))

theorem positiveArea_eq_closedPrimeArea (U V : ℝ) :
    positiveAreaCellSum (relativeNonsplitPrimeCellScore CommutatorField Upper) (1/2) U V =
      closedPrimeArea U V := by
  simp only [positiveAreaCellSum, closedPrimeArea, clippedLogEndpoint, pos_score, mul_sum]
  apply sum_congr rfl
  intro m _
  ring_nf

/-- Truncation above one and below height one preserves every threshold in (0,1/2). -/
def windowLogRate (δ U : ℝ) : ℝ :=
  min 1 (Real.log (max 1 (closedPrimeArea U ((1+δ)*U))) / max 1 U)

/-- Infimum over fixed positive widths of the lower exponential growth rate at infinity. -/
def cofinalPrimeAreaExponent : ℝ :=
  sInf (Set.range (fun δ : Set.Ioi (0:ℝ) ↦ liminf (windowLogRate δ.1) atTop))

private theorem rate_range (δ U : ℝ) : 0 ≤ windowLogRate δ U ∧ windowLogRate δ U ≤ 1 := by
  refine ⟨le_min (by norm_num) (div_nonneg (Real.log_nonneg (le_max_left _ _)) ?_), min_le_left _ _⟩
  exact zero_le_one.trans (le_max_left _ _)

private theorem rate_le_iff (δ : ℝ) {U a : ℝ} (hU : 1 ≤ U) (ha : 0 ≤ a) (ha1 : a < 1) :
    windowLogRate δ U ≤ a ↔ closedPrimeArea U ((1+δ)*U) ≤ Real.exp (a*U) := by
  have hu : 0 < U := zero_lt_one.trans_le hU
  have hlog : 0 < max 1 (closedPrimeArea U ((1+δ)*U)) := zero_lt_one.trans_le (le_max_left _ _)
  rw [windowLogRate, max_eq_right hU, min_le_iff, or_iff_right ha1.not_ge,
    div_le_iff₀ hu, Real.log_le_iff_le_exp hlog, max_le_iff,
    and_iff_right (Real.one_le_exp (mul_nonneg ha hu.le))]

/-- The exact historical cofinal obligation is the vanishing of this single scalar exponent. -/
theorem cofinalRelativeNonsplitArea_iff_exponent_zero :
    CofinalPositiveCellArea (relativeNonsplitPrimeCellScore CommutatorField Upper) ↔
    cofinalPrimeAreaExponent = 0 := by
  let rates := Set.range (fun d : Set.Ioi (0:ℝ) ↦ liminf (windowLogRate d.1) atTop)
  have ne : rates.Nonempty := ⟨_, ⟨⟨1, Set.mem_Ioi.mpr (show (0:ℝ) < 1 by norm_num)⟩,rfl⟩⟩
  have nonneg (δ : ℝ) : 0 ≤ liminf (windowLogRate δ) atTop :=
    le_liminf_of_le (isCoboundedUnder_ge_of_le atTop (fun U ↦ (rate_range δ U).2))
      (Eventually.of_forall fun U ↦ (rate_range δ U).1)
  have lower : ∀ b ∈ rates, (0:ℝ) ≤ b := fun _ ⟨δ,h⟩ ↦ h ▸ nonneg δ.1
  have hb : BddBelow rates := ⟨0,lower⟩
  change _ ↔ sInf rates = 0
  constructor
  · intro area
    apply le_antisymm _ (le_csInf ne lower)
    by_contra! hp
    let a := min (sInf rates / 2) (1/4)
    have ha : 0 < a := lt_min (by linarith) (by norm_num)
    have ha' : a < 1/2 := (min_le_right _ _).trans_lt (by norm_num)
    obtain ⟨δ,hδ,good⟩ := area a ha ha'
    have freq : ∃ᶠ U in atTop, windowLogRate δ U ≤ a := by
      apply frequently_atTop.mpr
      intro t
      obtain ⟨U,hU,_,h⟩ := good (max t 1)
      rw [positiveArea_eq_closedPrimeArea] at h
      exact ⟨U,(le_max_left _ _).trans hU,(rate_le_iff δ ((le_max_right _ _).trans hU) ha.le
        (ha'.trans (by norm_num))).2 h⟩
    have leA := liminf_le_of_frequently_le freq
      (isBoundedUnder_of_eventually_ge (Eventually.of_forall fun U ↦ (rate_range δ U).1))
    have hmem : liminf (windowLogRate δ) atTop ∈ rates := ⟨⟨δ,hδ⟩,rfl⟩
    have h := (csInf_le hb hmem).trans leA
    have hsmall : a ≤ sInf rates/2 := min_le_left _ _
    linarith
  · intro zero a ha ha'
    obtain ⟨_,⟨δ,rfl⟩,hlt⟩ := exists_lt_of_csInf_lt ne (zero ▸ ha : sInf rates < a)
    have freq := frequently_lt_of_liminf_lt
      (isCoboundedUnder_ge_of_le atTop (fun U ↦ (rate_range δ.1 U).2)) hlt
    refine ⟨δ.1,δ.2,?_⟩
    intro t
    obtain ⟨U,hU,h⟩ := frequently_atTop.mp freq (max t 1)
    have hu : 1 ≤ U := (le_max_right _ _).trans hU
    refine ⟨U,(le_max_left _ _).trans hU,zero_le_one.trans hu,?_⟩
    rw [positiveArea_eq_closedPrimeArea]
    exact (rate_le_iff δ.1 hu ha.le (ha'.trans (by norm_num))).1 h.le

end
end FieldTarget.MinimalCompositum

#print axioms FieldTarget.MinimalCompositum.relativeNonsplitPrimeCellScore_eq_log_ratio
#print axioms FieldTarget.MinimalCompositum.prod_primes_eq_square_iff
#print axioms FieldTarget.MinimalCompositum.relativeNonsplitPrimeCellScore_eq_zero_iff_empty
#print axioms FieldTarget.MinimalCompositum.relativeNonsplitPrimeCellScore_eq_fixed_log_mass
#print axioms FieldTarget.MinimalCompositum.fixed_log_share_ne_one_third
#print axioms FieldTarget.MinimalCompositum.positiveArea_eq_closedPrimeArea
#print axioms FieldTarget.MinimalCompositum.cofinalRelativeNonsplitArea_iff_exponent_zero
