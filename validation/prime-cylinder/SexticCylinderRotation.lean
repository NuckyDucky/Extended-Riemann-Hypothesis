import SuperZeta.CylinderPhase
import PrimeHornOutsideIn
import DirichletFieldApplications

/-! Measuring the two signed volumes of the discriminant −23 sextic using
the relative angular displacement on the line w = 1/2 + 2iT. -/
namespace PrimeHorn.SexticRotation
noncomputable section
open Set MeasureTheory FieldTarget SuperZeta.CylinderPhase ArtinPrimitiveRootsConjecture
open SuperZetaResearch.LiuComparison

/-- Integrate one reading against the measured cosine on the whole window. -/
def reading (g : ℝ → ℝ) (a l r : ℝ) : ℝ :=
  ∫ u in Ioc l r, g u * projection a (spacing a l r) u

/-- Absolute value is taken after the prime weights in a slice have been added.
The signed and unsigned integrals use the identical phase reference. -/
def deficit (a l r : ℝ) : ℝ :=
  reading (fun u => |exactTraceReading u|) a l r - |reading exactTraceReading a l r|

private theorem part_integrable {g : ℝ → ℝ} (hg : Measurable g)
    (habs : ∀ u, |g u| = |exactTraceReading u|) {a l r : ℝ} (hl : 0 ≤ l) :
    IntegrableOn (fun u => max (g u) 0 * projection a (spacing a l r) u) (Ioc l r) := by
  refine Integrable.mono' (sextic_side_integrable hg habs hl)
    (((hg.max measurable_const).mul (by unfold projection; fun_prop)).aestronglyMeasurable) ?_
  apply Filter.Eventually.of_forall
  intro u
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (le_max_right _ _)]
  exact mul_le_of_le_one_right (le_max_right _ _) (abs_le.mpr
    ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩)

private theorem side_bounds {g : ℝ → ℝ} (hg : Measurable g)
    (habs : ∀ u, |g u| = |exactTraceReading u|) (a l r : ℝ) (hl : 0 ≤ l) :
    (∫ u in Ioc l r, max (g u) 0)/2 ≤ reading (fun u => max (g u) 0) a l r ∧
    reading (fun u => max (g u) 0) a l r ≤ ∫ u in Ioc l r, max (g u) 0 := by
  have hi := sextic_side_integrable (b := r) hg habs hl
  have hj := part_integrable (a := a) (r := r) hg habs hl
  unfold reading
  constructor
  · rw [← integral_div]
    apply integral_mono_ae (hi.div_const 2) hj
    apply (ae_restrict_iff' measurableSet_Ioc).2
    apply Filter.Eventually.of_forall
    intro u hu
    have hk := (projection_bounds a l r ⟨hu.1.le, hu.2⟩).1
    simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_left hk (le_max_right (g u) 0)
  · apply integral_mono_ae hj hi
    apply Filter.Eventually.of_forall
    intro u
    exact mul_le_of_le_one_right (le_max_right _ _) (Real.cos_le_one _)

private theorem pos_add_neg (x : ℝ) : max x 0 + max (-x) 0 = |x| := by
  rcases le_total 0 x with h|h
  · simp [h, neg_nonpos.mpr h]
  · simp [h, neg_nonneg.mpr h, abs_of_nonpos h]

private theorem pos_sub_neg (x : ℝ) : max x 0 - max (-x) 0 = x := by
  rcases le_total 0 x with h|h
  · simp [h, neg_nonpos.mpr h]
  · simp [h, neg_nonneg.mpr h]

/-- The deficit of the two directly measured integrals is twice the
smaller projected mass, including windows on which its side switches. -/
theorem deficit_eq (a l r : ℝ) (hl : 0 ≤ l) :
    deficit a l r = 2 * min
      (reading (fun u => max (exactTraceReading u) 0) a l r)
      (reading (fun u => max (-exactTraceReading u) 0) a l r) := by
  have hp := part_integrable (a := a) (r := r) sextic_reading_measurable (fun _ => rfl) hl
  have hneg : Measurable (fun u => -exactTraceReading u) := sextic_reading_measurable.neg
  have hn := part_integrable (a := a) (r := r) hneg
    (fun u => abs_neg (exactTraceReading u)) hl
  let P := reading (fun u => max (exactTraceReading u) 0) a l r
  let N := reading (fun u => max (-exactTraceReading u) 0) a l r
  have ht : reading (fun u => |exactTraceReading u|) a l r = P+N := by
    unfold P N reading
    rw [← integral_add hp hn]
    exact integral_congr_ae (Filter.Eventually.of_forall fun u => by dsimp only; rw [← add_mul, pos_add_neg])
  have hs : reading exactTraceReading a l r = P-N := by
    unfold P N reading
    rw [← integral_sub hp hn]
    exact integral_congr_ae (Filter.Eventually.of_forall fun u => by dsimp only; rw [← sub_mul, pos_sub_neg])
  change deficit a l r = 2 * min P N
  rw [deficit, ht, hs]
  rcases le_total P N with h|h
  · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]; ring
  · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]; ring

/-- Quantitative comparison with the actual sextic cylinder, on every window. -/
theorem volume_bounds (a δ U : ℝ) (hU : 0 ≤ U) :
    sexticSmallerDiskVolume δ U ≤ deficit a U ((1+δ)*U) ∧
    deficit a U ((1+δ)*U) ≤ 2*sexticSmallerDiskVolume δ U := by
  let r := (1+δ)*U
  have hp := side_bounds sextic_reading_measurable (fun _ => rfl) a U r hU
  have hneg : Measurable (fun u => -exactTraceReading u) := sextic_reading_measurable.neg
  have hn := side_bounds hneg (fun u => abs_neg (exactTraceReading u)) a U r hU
  rw [deficit_eq a U _ hU, sexticSmallerDiskVolume,
    signed_disk_volume_eq sextic_reading_measurable, signed_disk_volume_eq hneg,
    integral_Icc_eq_integral_Ioc, integral_Icc_eq_integral_Ioc]
  dsimp only [r] at hp hn
  constructor
  · rcases le_total (reading (fun u => max (exactTraceReading u) 0) a U ((1+δ)*U))
      (reading (fun u => max (-exactTraceReading u) 0) a U ((1+δ)*U)) with h|h
    · rw [min_eq_left h]; exact (min_le_left _ _).trans (by linarith only [hp.1])
    · rw [min_eq_right h]; exact (min_le_right _ _).trans (by linarith only [hn.1])
  · exact mul_le_mul_of_nonneg_left (min_le_min hp.2 hn.2) (by norm_num)

/-- The phase reference may depend on the window. -/
def CofinalReadings (reference : ℝ → ℝ → ℝ) : Prop :=
  ∀ κ : ℝ, 0 < κ → κ < 1/2 → ∃ δ > 0, ∀ U₀ : ℝ, ∃ U ≥ U₀,
    deficit (reference δ U) U ((1+δ)*U) ≤ Real.exp (κ*U)

theorem cofinal_iff (reference : ℝ → ℝ → ℝ) :
    CofinalReadings reference ↔ CofinalSexticVolumes := by
  constructor
  · intro h κ hk hk'
    obtain ⟨δ, hδ, hh⟩ := h κ hk hk'
    refine ⟨δ,hδ,fun t => ?_⟩
    obtain ⟨U,hU,hw⟩ := hh (max t 0)
    exact ⟨U,(le_max_left ..).trans hU, ((volume_bounds _ _ _ ((le_max_right ..).trans hU)).1).trans hw⟩
  · intro h κ hk hk'
    obtain ⟨δ,hδ,hh⟩ := h (κ/2) (by linarith) (by linarith)
    refine ⟨δ,hδ,fun t => ?_⟩
    obtain ⟨U,hU,hw⟩ := hh (max t (1/(κ/2)))
    have htop := (le_max_right t (1/(κ/2))).trans hU
    have hpos : 0 < κ/2 := by linarith
    have hU0 : 0 ≤ U := (by positivity : 0 ≤ 1/(κ/2)).trans htop
    have hlarge : 1 ≤ (κ/2)*U := by simpa [mul_comm] using (div_le_iff₀ hpos).mp htop
    have he : 2 ≤ Real.exp ((κ/2)*U) := by linarith [Real.add_one_le_exp ((κ/2)*U)]
    refine ⟨U,(le_max_left ..).trans hU, ((volume_bounds _ _ _ hU0).2).trans ?_⟩
    calc 2*sexticSmallerDiskVolume δ U ≤ 2*Real.exp ((κ/2)*U) := by gcongr
         _ ≤ Real.exp ((κ/2)*U)*Real.exp ((κ/2)*U) := by gcongr
         _ = Real.exp (κ*U) := by rw [← Real.exp_add]; congr 1; ring

theorem sexticRH_of_rotated_readings (reference : ℝ → ℝ → ℝ) (h : CofinalReadings reference) :
    DedekindZetaRH Discriminant23GaloisField := by
  apply sextic_rh_of_cofinal_volumes _ ((cofinal_iff reference).mp h)
  exact (compactDirichlet_premise_eq ▸ publishedDirichletOnFieldPin) 23

end
end PrimeHorn.SexticRotation
#print axioms PrimeHorn.SexticRotation.deficit_eq
#print axioms PrimeHorn.SexticRotation.volume_bounds
#print axioms PrimeHorn.SexticRotation.cofinal_iff
#print axioms PrimeHorn.SexticRotation.sexticRH_of_rotated_readings
