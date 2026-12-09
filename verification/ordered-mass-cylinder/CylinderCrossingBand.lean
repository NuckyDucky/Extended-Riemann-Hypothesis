import CylinderMatchingLoss

namespace OrderedMass
open Finset
open scoped Classical
noncomputable section

/-- Unclipped distance from a translation to a closed crossing interval. -/
def translationDistance (l h s : ℝ) : ℝ := max 0 (l-s) + max 0 (s-h)

theorem distance_le_radius {l h s r : ℝ} (hlh : l ≤ h) (hr : 0 ≤ r)
    (hl : l ≤ s+r) (hh : s-r ≤ h) :
    translationDistance l h s ≤ r := by
  unfold translationDistance
  by_cases hs : l ≤ s
  · rw [max_eq_left (sub_nonpos.mpr hs), zero_add]
    exact max_le hr (by linarith)
  · have h' : s ≤ h := (le_of_lt (lt_of_not_ge hs)).trans hlh
    rw [max_eq_left (sub_nonpos.mpr h'), add_zero]
    exact max_le hr (by linarith)

def lowerTop (S : Finset (ℝ × ℝ)) (hS : S.Nonempty) : ℝ :=
  (S.image Prod.fst).max' (hS.image Prod.fst)

def upperBottom (S : Finset (ℝ × ℝ)) (hS : S.Nonempty) : ℝ :=
  (S.image Prod.snd).min' (hS.image Prod.snd)

def crossingCenter (S : Finset (ℝ × ℝ)) (hS : S.Nonempty) : ℝ :=
  (lowerTop S hS + upperBottom S hS)/2

def crossingRadius (S : Finset (ℝ × ℝ)) (hS : S.Nonempty) : ℝ :=
  max 0 (lowerTop S hS - upperBottom S hS)/2

theorem crossing_radius_nonneg (S : Finset (ℝ × ℝ)) (hS : S.Nonempty) :
    0 ≤ crossingRadius S hS := by
  unfold crossingRadius
  positivity

theorem crossing_center_bound (S : Finset (ℝ × ℝ)) (hS : S.Nonempty)
    (p : ℝ × ℝ) (hp : p ∈ S) (hpOrder : p.1 ≤ p.2) :
    translationDistance p.1 p.2 (crossingCenter S hS) ≤ crossingRadius S hS := by
  have hL : p.1 ≤ lowerTop S hS := by
    unfold lowerTop
    exact Finset.le_max' _ _ (Finset.mem_image.mpr ⟨p,hp,rfl⟩)
  have hH : upperBottom S hS ≤ p.2 := by
    unfold upperBottom
    exact Finset.min'_le _ _ (Finset.mem_image.mpr ⟨p,hp,rfl⟩)
  apply distance_le_radius hpOrder (crossing_radius_nonneg S hS)
  · unfold crossingCenter crossingRadius
    linarith [le_max_right (0:ℝ) (lowerTop S hS - upperBottom S hS)]
  · unfold crossingCenter crossingRadius
    linarith [le_max_right (0:ℝ) (lowerTop S hS - upperBottom S hS)]

/-- The center minimizes the maximum UNCLIPPED crossing distance. This
does not claim to minimize integrated loss or clipped distance. -/
theorem crossing_radius_minimal (S : Finset (ℝ × ℝ)) (hS : S.Nonempty)
    (s r : ℝ) (hr : 0 ≤ r)
    (h : ∀ p ∈ S, translationDistance p.1 p.2 s ≤ r) :
    crossingRadius S hS ≤ r := by
  have hL : lowerTop S hS ≤ s+r := by
    unfold lowerTop
    apply Finset.max'_le
    intro z hz
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hz
    have hp' := h p hp
    unfold translationDistance at hp'
    linarith [le_max_right (0:ℝ) (p.1-s), le_max_left (0:ℝ) (s-p.2)]
  have hH : s-r ≤ upperBottom S hS := by
    unfold upperBottom
    apply Finset.le_min'
    intro z hz
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hz
    have hp' := h p hp
    unfold translationDistance at hp'
    linarith [le_max_left (0:ℝ) (p.1-s), le_max_right (0:ℝ) (s-p.2)]
  unfold crossingRadius
  have hh : max 0 (lowerTop S hS - upperBottom S hS) ≤ 2*r :=
    max_le (by linarith) (by linarith)
  linarith

end
end OrderedMass

namespace PrimeHorn.PrimePair
open FieldTarget OrderedMass Finset Set MeasureTheory SuperZetaResearch.LiuComparison
open scoped Classical
open private decay_integral_Ioc from PrimeHornWindowBounds
noncomputable section

def unshiftedDiscrepancy (n : ℕ) : ℝ :=
  massPrefix positiveWeight n - massPrefix negativeWeight n

theorem mass_discrepancy_shift (s : ℝ) (n : ℕ) :
    massDiscrepancy s n = unshiftedDiscrepancy n - s := by
  unfold massDiscrepancy unshiftedDiscrepancy translatedPrefix
  ring

theorem unshifted_discrepancy_eq_signed_prefix (P : PlaceChoices) (n : ℕ) :
    unshiftedDiscrepancy n =
      ∑ p ∈ range n, signedPrimeCoefficient P p * Real.log p := by
  unfold unshiftedDiscrepancy massPrefix
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro p _
  rw [signedPrimeCoefficient_mul_log P]
  unfold positiveWeight negativeWeight
  rcases le_total 0 (discriminant23PrimeLogWeight p) with hp|hp
  · rw [max_eq_left hp, max_eq_right (neg_nonpos.mpr hp)]
    ring
  · rw [max_eq_right hp, max_eq_left (neg_nonneg.mpr hp)]
    ring

def crossingInterval (i j : ℕ) : ℝ × ℝ :=
  (min (unshiftedDiscrepancy i) (unshiftedDiscrepancy j),
   max (unshiftedDiscrepancy i) (unshiftedDiscrepancy j))

theorem crossing_distance_read (s u : ℝ) :
    crossingDistance s u =
      translationDistance (crossingInterval (activeLo u) (activeHi u)).1
        (crossingInterval (activeLo u) (activeHi u)).2 s := by
  let x := unshiftedDiscrepancy (activeLo u)
  let y := unshiftedDiscrepancy (activeHi u)
  have hx : massPrefix positiveWeight (activeLo u) -
      translatedPrefix negativeWeight s (activeLo u) = x-s :=
    mass_discrepancy_shift s (activeLo u)
  have hy : massPrefix positiveWeight (activeHi u) -
      translatedPrefix negativeWeight s (activeHi u) = y-s :=
    mass_discrepancy_shift s (activeHi u)
  have hx' : translatedPrefix negativeWeight s (activeLo u) -
      massPrefix positiveWeight (activeLo u) = s-x := by linarith [hx]
  have hy' : translatedPrefix negativeWeight s (activeHi u) -
      massPrefix positiveWeight (activeHi u) = s-y := by linarith [hy]
  unfold crossingDistance intervalDistance
  rw [hx,hy,hx',hy']
  change max 0 (min (x-s) (y-s)) + max 0 (min (s-x) (s-y)) =
    max 0 (min x y - s) + max 0 (s - max x y)
  rcases le_total x y with h|h
  · rw [min_eq_left (show x-s ≤ y-s by linarith),
      min_eq_right (show s-y ≤ s-x by linarith), min_eq_left h, max_eq_right h]
  · rw [min_eq_right (show y-s ≤ x-s by linarith),
      min_eq_left (show s-x ≤ s-y by linarith), min_eq_right h, max_eq_left h]

/-- The finite collection contains exactly the index pairs realized in the
actual window, rather than all unrelated pairs of indices below the cutoff. -/
def windowCrossings (N : ℕ) (a b : ℝ) : Finset (ℝ × ℝ) :=
  (((range (N+1)).product (range (N+1))).filter
    (fun p : ℕ × ℕ => ∃ u ∈ Set.Ioc a b, activeLo u = p.1 ∧ activeHi u = p.2)).image
      (fun p => crossingInterval p.1 p.2)

theorem window_crossing_mem {N : ℕ} {a b u : ℝ}
    (hN : Real.exp b < N) (hu : u ∈ Set.Ioc a b) :
    crossingInterval (activeLo u) (activeHi u) ∈ windowCrossings N a b := by
  have hhi : activeHi u ≤ N :=
    Nat.ceil_le.mpr ((Real.exp_le_exp.mpr hu.2).trans hN.le)
  have hlo := (active_order u).trans hhi
  unfold windowCrossings
  apply Finset.mem_image.mpr
  refine ⟨(activeLo u, activeHi u), ?_, rfl⟩
  apply Finset.mem_filter.mpr
  exact ⟨Finset.mem_product.mpr
    ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hlo),
      Finset.mem_range.mpr (Nat.lt_succ_of_le hhi)⟩,
    ⟨u,hu,rfl,rfl⟩⟩

theorem window_crossings_nonempty {N : ℕ} {a b : ℝ}
    (hab : a < b) (hN : Real.exp b < N) :
    (windowCrossings N a b).Nonempty :=
  ⟨_, window_crossing_mem hN (show b ∈ Set.Ioc a b from ⟨hab,le_rfl⟩)⟩

theorem window_matching_loss_bound (P : PlaceChoices) {N : ℕ} {a b : ℝ}
    (ha : 0 ≤ a) (hab : a < b) (hN : Real.exp b < N)
    (hS : (windowCrossings N a b).Nonempty) :
    let S := windowCrossings N a b
    let s := crossingCenter S hS
    let r := crossingRadius S hS
    min (gross N positiveWeight a b) (gross N negativeWeight a b) -
      overlap (shiftedAllocation N s) a b ≤
      AllRanks.area P a b + 2*r*(Real.exp (-(1/2:ℝ)*a) - Real.exp (-(1/2:ℝ)*b)) := by
  let S := windowCrossings N a b
  let s := crossingCenter S hS
  let r := crossingRadius S hS
  change _ ≤ AllRanks.area P a b + 2*r*_
  have hr : 0 ≤ r := crossing_radius_nonneg S hS
  have hp := side_pulse_integrable N positiveWeight a b
  have hm := pair_pulse_integrable (shiftedAllocation N s) a b
  have hpos := sextic_side_integrable sextic_reading_measurable (fun _u => rfl) (b := b) ha
  have hf : IntegrableOn (matchingLoss N s) (Set.Ioc a b) := by
    unfold matchingLoss
    exact (hp.sub hpos).sub hm
  have hg : IntegrableOn (fun u : ℝ => r*Real.exp (-(1/2:ℝ)*u)) (Set.Ioc a b) :=
    (by fun_prop : Continuous (fun u : ℝ => r*Real.exp (-(1/2:ℝ)*u))).integrableOn_Icc.mono_set
      Ioc_subset_Icc_self
  have hle : (∫ u in Set.Ioc a b, matchingLoss N s u) ≤
      ∫ u in Set.Ioc a b, r*Real.exp (-(1/2:ℝ)*u) := by
    apply setIntegral_mono_on hf hg measurableSet_Ioc
    intro u hu
    have huN := (Real.exp_le_exp.mpr hu.2).trans_lt hN
    rw [matching_loss_geometry s u huN]
    apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
    apply (min_le_right _ _).trans
    rw [crossing_distance_read]
    exact crossing_center_bound S hS _ (window_crossing_mem hN hu) (min_le_max)
  have hint : (∫ u in Set.Ioc a b, r*Real.exp (-(1/2:ℝ)*u)) =
      2*r*(Real.exp (-(1/2:ℝ)*a) - Real.exp (-(1/2:ℝ)*b)) := by
    rw [integral_const_mul, decay_integral_Ioc, ite_eq_left hab]
    ring
  rw [hint] at hle
  change min (gross N positiveWeight a b) (gross N negativeWeight a b) -
    overlap (shiftedAllocation N s) a b ≤ _
  rw [residual_eq_area_add_matching_loss P s ha hab.le hN]
  exact add_le_add_left hle _

end
end PrimeHorn.PrimePair
#print axioms OrderedMass.distance_le_radius
#print axioms OrderedMass.crossing_center_bound
#print axioms OrderedMass.crossing_radius_minimal
#print axioms PrimeHorn.PrimePair.mass_discrepancy_shift
#print axioms PrimeHorn.PrimePair.unshifted_discrepancy_eq_signed_prefix
#print axioms PrimeHorn.PrimePair.crossing_distance_read
#print axioms PrimeHorn.PrimePair.window_crossing_mem
#print axioms PrimeHorn.PrimePair.window_crossings_nonempty
#print axioms PrimeHorn.PrimePair.window_matching_loss_bound
