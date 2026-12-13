import DiskMatrixBoxes

/-!
# Passing rational certificates from a strict analytic margin

The total noise appears twice before the norm comparison. One copy controls
the difference between the true and measured scores. The other is the error
allowance charged by the checker itself.
-/

namespace FieldTarget.DiskMatrix

open Filter

variable {m d : ℕ} {u v : ℕ → ℂ} {g : ℕ → ℝ}
    {a : Fin m → ℚ × ℚ} {b : Fin d → ℚ × ℚ} {e : Fin m → ℚ} {r R B : ℚ}

theorem checkBound_le_of_enclosure (hr : 0 ≤ r) (hrR : r < R) (hB : 0 ≤ B)
    (he : ∀ i, 0 ≤ e i) (hu : ∀ i < m, ‖u i - column a i‖ ≤ allow e i)
    (b : Fin d → ℚ × ℚ) :
    (checkBound a b e r R B : ℝ) ≤
      2 * score u b r R B m + 4 * noise b (allow e) r m := by
  have hrev : ∀ i < m, ‖column a i - u i‖ ≤ allow e i := by
    intro i hi
    rw [norm_sub_rev]
    exact hu i hi
  have hscore := score_le_add_noise (r := (r : ℝ)) (R := (R : ℝ)) (B := (B : ℝ))
    b (by exact_mod_cast hr) (by exact_mod_cast hrR) hrev le_rfl
  refine (checkBound_le_twice a b e hr hrR hB he).trans ?_
  linarith only [hscore]

theorem passes_of_enclosure (hr : 0 ≤ r) (hrR : r < R) (hB : 0 ≤ B)
    (he : ∀ i, 0 ≤ e i) (hu : ∀ i < m, ‖u i - column a i‖ ≤ allow e i)
    (hs : 2 * score u b r R B m + 4 * noise b (allow e) r m < 1) :
    passes a b e r R B = true := by
  refine (passes_iff _ _ _ _ _ _).mpr ⟨hr, hrR, hB, he, ?_⟩
  exact_mod_cast (checkBound_le_of_enclosure hr hrR hB he hu b).trans_lt hs

/-- Rounding an approximate jet v and widening by its known errors g succeeds
at every sufficiently high precision, provided the combined margin is strict. -/
theorem eventually_passes_near_of_slack (hr : 0 ≤ r) (hrR : r < R) (hB : 0 ≤ B)
    (hg : ∀ i < m, ‖u i - v i‖ ≤ g i)
    (hs : 2 * score u b r R B m + 4 * noise b g r m < 1) :
    ∀ᶠ n in atTop,
      (∀ i < m, g i + ‖v i - column (dyadicCenters m v n) i‖ ≤ allow (dyadicRadii m g n) i) ∧
      (∀ i < m, ‖u i - column (dyadicCenters m v n) i‖ ≤ allow (dyadicRadii m g n) i) ∧
      passes (dyadicCenters m v n) b (dyadicRadii m g n) r R B = true := by
  let ε := (1 - (2 * score u b r R B m + 4 * noise b g r m)) / 4
  have hε : 0 < ε := div_pos (sub_pos.mpr hs) (by norm_num)
  have hg0 : ∀ i < m, 0 ≤ g i := fun i hi => (norm_nonneg _).trans (hg i hi)
  have hr' : 0 ≤ (r : ℝ) := by exact_mod_cast hr
  filter_upwards [eventually_dyadic_boxes m v g b hr' hε hg0] with n hn
  obtain ⟨he, hv, hnoise⟩ := hn
  have hu : ∀ i < m, ‖u i - column (dyadicCenters m v n) i‖ ≤ allow (dyadicRadii m g n) i := by
    intro i hi
    have ht := dist_triangle (u i) (v i) (column (dyadicCenters m v n) i)
    simp only [dist_eq_norm] at ht
    exact (ht.trans (add_le_add (hg i hi) le_rfl)).trans (hv i hi)
  refine ⟨hv, hu, passes_of_enclosure hr hrR hB he hu ?_⟩
  unfold ε at hnoise
  linarith only [hnoise]

theorem exists_passes_near (hr : 0 ≤ r) (hrR : r < R) (hB : 0 ≤ B)
    (hs : score u b r R B m < 1/4) (hg : ∀ i < m, ‖u i - v i‖ ≤ g i)
    (hn : noise b g r m < 1/32) :
    ∃ a : Fin m → ℚ × ℚ, ∃ e : Fin m → ℚ,
      (∀ i < m, g i + ‖v i - column a i‖ ≤ allow e i) ∧
      (∀ i < m, ‖u i - column a i‖ ≤ allow e i) ∧
      passes a b e r R B = true := by
  have h : 2 * score u b r R B m + 4 * noise b g r m < 1 := by linarith only [hs, hn]
  obtain ⟨n, hpass⟩ := (eventually_passes_near_of_slack hr hrR hB hg h).exists
  exact ⟨dyadicCenters m v n, dyadicRadii m g n, hpass⟩

theorem exists_passes (hr : 0 ≤ r) (hrR : r < R) (hB : 0 ≤ B)
    (hs : score u b r R B m < 1/4) :
    ∃ a : Fin m → ℚ × ℚ, ∃ e : Fin m → ℚ,
      (∀ i < m, ‖u i - column a i‖ ≤ allow e i) ∧
      passes a b e r R B = true := by
  obtain ⟨a, e, he, hu, hn⟩ := exists_boxes m u b
    (show 0 ≤ (r : ℝ) by exact_mod_cast hr) (show (0 : ℝ) < 1/8 by norm_num)
  exact ⟨a, e, hu, passes_of_enclosure hr hrR hB he hu (by linarith only [hs, hn])⟩

end FieldTarget.DiskMatrix

#print axioms FieldTarget.DiskMatrix.checkBound_le_of_enclosure
#print axioms FieldTarget.DiskMatrix.passes_of_enclosure
#print axioms FieldTarget.DiskMatrix.eventually_passes_near_of_slack
#print axioms FieldTarget.DiskMatrix.exists_passes_near
#print axioms FieldTarget.DiskMatrix.exists_passes
