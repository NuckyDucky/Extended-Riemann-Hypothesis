import DedekindFiniteStripCounts

/-! A cofinal count can allow an excess of three when off-line zeros
have multiplicity at least two and reflection supplies a distinct zero. -/

namespace FieldTarget

open ArtinPrimitiveRootsConjecture Complex
open scoped BigOperators ComplexConjugate

theorem stripZerosOnLine_of_cofinal_excess_le_three
    (f : NonzeroEntireFunction)
    (hreflect : ∀ w : ℂ, 0 < w.re → w.re < 1 → f w = 0 → f (1 - conj w) = 0)
    (hmultiple : ∀ w : ℂ, 0 < w.re → w.re < 1 → w.re ≠ 1 / 2 →
      f w = 0 → 2 ≤ analyticOrderNatAt f.toFun w)
    (hcount : ∀ H : ℝ, ∃ T : ℝ, H ≤ T ∧
      f.stripZeroCount T (fun _ ↦ True) ≤ f.stripZeroCount T (fun w ↦ w.re = 1 / 2) + 3) :
    StripZerosOnLine f.toFun := by
  classical
  intro w hlo hhi hz
  by_contra hOff
  let v : ℂ := 1 - conj w
  have hvRe : v.re = 1 - w.re := by simp [v, Complex.sub_re]
  have hvIm : v.im = w.im := by simp [v, Complex.sub_im]
  have hvlo : 0 < v.re := by rw [hvRe]; linarith
  have hvhi : v.re < 1 := by rw [hvRe]; linarith
  have hvOff : v.re ≠ 1 / 2 := by
    intro heq
    apply hOff
    linarith
  have hvzero : f v = 0 := hreflect w hlo hhi hz
  have hDistinct : w ≠ v := by
    intro heq
    apply hOff
    have hReEq := congrArg Complex.re heq
    linarith
  obtain ⟨T, hT, hCounts⟩ := hcount |w.im|
  let S := (f.stripZeros T).filter (fun z ↦ ¬ z.re = 1 / 2)
  let m := analyticOrderNatAt f.toFun
  have hwMem : w ∈ S :=
    Finset.mem_filter.mpr ⟨(f.mem_stripZeros T w).mpr ⟨hlo, hhi, hT, hz⟩, hOff⟩
  have hvMem : v ∈ S :=
    Finset.mem_filter.mpr ⟨(f.mem_stripZeros T v).mpr ⟨hvlo, hvhi, by rw [hvIm]; exact hT, hvzero⟩, hvOff⟩
  have hsub : ({w, v} : Finset ℂ) ⊆ S := by
    intro z hm
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    obtain rfl | rfl := hm
    · exact hwMem
    · exact hvMem
  have htwo : m w + m v ≤ ∑ z ∈ S, m z := by
    calc
      _ = ∑ z ∈ ({w, v} : Finset ℂ), m z := by simp [hDistinct]
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ ↦ Nat.zero_le _)
  have hsum := Finset.sum_filter_add_sum_filter_not (f.stripZeros T) (fun z : ℂ ↦ z.re = 1 / 2) m
  simp only [NonzeroEntireFunction.stripZeroCount, Finset.filter_true] at hCounts
  change (∑ z ∈ f.stripZeros T, m z) ≤ (∑ z ∈ (f.stripZeros T).filter (fun z ↦ z.re = 1 / 2), m z) + 3 at hCounts
  change (∑ z ∈ (f.stripZeros T).filter (fun z ↦ z.re = 1 / 2), m z) + (∑ z ∈ S, m z) = _ at hsum
  have hwOrder : 2 ≤ m w := hmultiple w hlo hhi hOff hz
  have hvOrder : 2 ≤ m v := hmultiple v hvlo hvhi hvOff hvzero
  omega

/-- The lower field's critical-line proof and same-input simple-zero descent
turn a bound on the excess count into Dedekind RH for the upper field. -/
theorem dedekindZetaRH_iff_cofinal_mixedTheta_excess_le_three
    (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L]
    (hK : DedekindZetaRH K)
    (hDescend : ∀ w : ℂ, 0 < w.re → w.re < 1 →
      analyticOrderNatAt (mixedThetaContinuation L) w = 1 → mixedThetaContinuation K w = 0) :
    DedekindZetaRH L ↔ ∀ H : ℝ, ∃ T : ℝ, H ≤ T ∧
      (mixedThetaCountingFunction L).stripZeroCount T (fun _ ↦ True) ≤
        (mixedThetaCountingFunction L).stripZeroCount T (fun w ↦ w.re = 1 / 2) + 3 := by
  refine ⟨?_, ?_⟩
  · intro hL H
    obtain ⟨T, hT, hcount⟩ := (dedekindZetaRH_iff_cofinal_mixedTheta_counts L).mp hL H
    exact ⟨T, hT, hcount.le.trans (Nat.le_add_right _ _)⟩
  · intro hcount
    let f := mixedThetaCountingFunction L
    have hreflect (w : ℂ) (hlo : 0 < w.re) (hhi : w.re < 1) (hz : f w = 0) :
        f (1 - conj w) = 0 := by
      have hn := (mixedThetaEntireReading_zero_iff L w hlo hhi).mp hz
      have hvRe : (1 - conj w : ℂ).re = 1 - w.re := by simp [Complex.sub_re]
      refine (mixedThetaEntireReading_zero_iff L (1 - conj w) ?_ ?_).mpr
        (mixedThetaContinuation_reflects L w hlo hhi hn)
      · rw [hvRe]
        linarith
      · rw [hvRe]
        linarith
    have hmultiple (w : ℂ) (hlo : 0 < w.re) (hhi : w.re < 1)
        (hOff : w.re ≠ 1 / 2) (hz : f w = 0) : 2 ≤ analyticOrderNatAt f.toFun w := by
      have hNe : analyticOrderNatAt f.toFun w ≠ 0 :=
        fun h ↦ ((f.orderNat_eq_zero_iff w).mp h) hz
      have hNe' : analyticOrderNatAt f.toFun w ≠ 1 := by
        intro h
        change analyticOrderNatAt (mixedThetaEntireReading L) w = 1 at h
        rw [mixedThetaEntireReading_orderNat_eq_continuation L hlo hhi] at h
        exact hOff (hK _ (mixedThetaContinuation_isDedekind K) w hlo hhi (hDescend w hlo hhi h))
      omega
    have hLine := stripZerosOnLine_of_cofinal_excess_le_three f hreflect hmultiple hcount
    apply (dedekindZetaRH_iff_cofinal_mixedTheta_counts L).mpr
    exact (f.stripZerosOnLine_iff_cofinalCounts).mp hLine

#check @dedekindZetaRH_iff_cofinal_mixedTheta_excess_le_three
#print axioms stripZerosOnLine_of_cofinal_excess_le_three
#print axioms dedekindZetaRH_iff_cofinal_mixedTheta_excess_le_three

end FieldTarget
