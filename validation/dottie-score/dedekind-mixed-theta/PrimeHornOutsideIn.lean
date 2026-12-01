import PrimeHornOrderedPath

/-! The part of the smaller volume gained by joining blocks is the
backtracking of the signed-volume path. An outside reference gives a
bound on this backtracking using only endpoints of adverse runs. -/

namespace PrimeHorn

open FieldTarget Finset MeasureTheory Set
open SuperZetaResearch.LiuComparison

noncomputable section

/-- The excess paid when blocks with different smaller sides are joined. -/
def joinCost {ι : Type*} (s : Finset ι) (d : ι → ℝ) : ℝ :=
  min (∑ j ∈ s, max (d j) 0) (∑ j ∈ s, max (-d j) 0)

private theorem pos_neg_parts (t : ℝ) :
    max t 0 + max (-t) 0 = |t| ∧ max t 0 - max (-t) 0 = t := by
  by_cases ht : 0 ≤ t
  · simp [max_eq_left ht, max_eq_right (neg_nonpos.mpr ht), abs_of_nonneg ht]
  · have hh := le_of_not_ge ht
    simp [max_eq_right hh, max_eq_left (neg_nonneg.mpr hh), abs_of_nonpos hh]

theorem joinCost_eq_variation {ι : Type*} (s : Finset ι) (d : ι → ℝ) :
    joinCost s d = ((∑ j ∈ s, |d j|) - |∑ j ∈ s, d j|) / 2 := by
  let P := ∑ j ∈ s, max (d j) 0
  let N := ∑ j ∈ s, max (-d j) 0
  have hSum : P + N = ∑ j ∈ s, |d j| := by
    dsimp [P, N]
    rw [← Finset.sum_add_distrib]
    exact sum_congr rfl fun j _ => (pos_neg_parts (d j)).1
  have hDiff : P - N = ∑ j ∈ s, d j := by
    dsimp [P, N]
    rw [← Finset.sum_sub_distrib]
    exact sum_congr rfl fun j _ => (pos_neg_parts (d j)).2
  change min P N = _
  rw [← hSum, ← hDiff]
  rcases le_total P N with h | h
  · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]
    ring
  · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]
    ring

theorem joinCost_neg {ι : Type*} (s : Finset ι) (d : ι → ℝ) :
    joinCost s (fun j => -d j) = joinCost s d := by
  simp only [joinCost, neg_neg]
  exact min_comm _ _

/-- Uniform error at the endpoints of downward runs. Each run is charged
once. The reference only has to increase between the two endpoints used. -/
theorem joinCost_le_of_endpoint_envelope {ι : Type*} (s : Finset ι)
    (start stop refStart refStop : ι → ℝ) (ε : ℝ)
    (hRef : ∀ j ∈ s, stop j < start j →
      |start j - refStart j| ≤ ε ∧ refStart j ≤ refStop j ∧ |stop j - refStop j| ≤ ε) :
    joinCost s (fun j => stop j - start j) ≤
      ((s.filter (fun j => stop j < start j)).card : ℝ) * (2 * ε) := by
  classical
  refine (min_le_right _ _).trans ?_
  let down := s.filter (fun j => stop j < start j)
  have h : (∑ j ∈ s, max (-(stop j - start j)) 0) =
      ∑ j ∈ down, (start j - stop j) := by
    rw [show down = s.filter (fun j => stop j < start j) from rfl, Finset.sum_filter]
    apply sum_congr rfl
    intro j _
    by_cases h : stop j < start j
    · rw [ite_eq_left h, neg_sub, max_eq_left (sub_nonneg.mpr h.le)]
    · rw [ite_eq_right h, neg_sub, max_eq_right (sub_nonpos.mpr (le_of_not_gt h))]
  rw [h]
  calc
    _ ≤ ∑ _j ∈ down, 2 * ε := by
      apply sum_le_sum
      intro j hj
      obtain ⟨hm, hd⟩ := mem_filter.mp hj
      obtain ⟨hs, hRise, ht⟩ := hRef j hm hd
      linarith [(abs_le.mp hs).2, (abs_le.mp ht).1]
    _ = _ := by simp [down, nsmul_eq_mul]

/-- A consecutive run of decreasing signed volumes only costs the net
drop between its outside endpoints. -/
theorem downward_run_telescopes (F : ℕ → ℝ) {m n : ℕ} (hmn : m ≤ n)
    (h : ∀ j ∈ Finset.Ico m n, F (j + 1) ≤ F j) :
    (∑ j ∈ Finset.Ico m n, max (F j - F (j + 1)) 0) = F m - F n := by
  induction n, hmn using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    rw [Finset.sum_Ico_succ_top hn, ih (fun j hj =>
      h j (Finset.Ico_subset_Ico_right n.le_succ hj)),
      max_eq_left (sub_nonneg.mpr (h n (Finset.mem_Ico.mpr ⟨hn, n.lt_succ_self⟩)))]
    ring

def posBlock (a b : ℝ) := signedDiskVolume 1 exactTraceReading a b
def negBlock (a b : ℝ) := signedDiskVolume (-1) (fun u => -exactTraceReading u) a b

theorem sextic_side_integrable {g : ℝ → ℝ} (hg : Measurable g)
    (habs : ∀ u, |g u| = |exactTraceReading u|) {a b : ℝ} (ha : 0 ≤ a) :
    IntegrableOn (fun u => max (g u) 0) (Ioc a b) := by
  obtain ⟨C, hC⟩ := discriminant23_classFactor_primeWindow_poleData.growth
  have hc : Continuous (fun u : ℝ => C * Real.exp (2*u)) := by fun_prop
  refine Integrable.mono' (hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
    (hg.max measurable_const).aestronglyMeasurable ?_
  apply (ae_restrict_iff' measurableSet_Ioc).2
  refine Filter.Eventually.of_forall fun u hu => ?_
  rw [Real.norm_of_nonneg (le_max_right _ _)]
  calc
    max (g u) 0 ≤ |g u| := max_le (le_abs_self _) (abs_nonneg _)
    _ = _ := habs u
    _ ≤ _ := by rw [exactTraceReading_eq]; exact hC u (ha.trans hu.1.le)

private theorem side_partition (side : ℝ) {g : ℝ → ℝ}
    (hg : Measurable g) (habs : ∀ u, |g u| = |exactTraceReading u|)
    (t : ℕ → ℝ) (ht : Monotone t) (h0 : 0 ≤ t 0) (m : ℕ) :
    signedDiskVolume side g (t 0) (t m) =
      ∑ j ∈ range m, signedDiskVolume side g (t j) (t (j + 1)) := by
  have hInt (j : ℕ) : IntervalIntegrable (fun u => max (g u) 0) volume (t j) (t (j+1)) := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (ht j.le_succ)]
    exact sextic_side_integrable hg habs (h0.trans (ht (Nat.zero_le j)))
  have hForm {a b : ℝ} (hab : a ≤ b) :
      signedDiskVolume side g a b = ∫ u in a..b, max (g u) 0 := by
    rw [signed_disk_volume_eq hg, intervalIntegral.integral_of_le hab, integral_Icc_eq_integral_Ioc]
  rw [hForm (ht (Nat.zero_le m)), ← intervalIntegral.sum_integral_adjacent_intervals
    (a := t) (n := m) (fun j _ => hInt j)]
  exact sum_congr rfl fun j _ => (hForm (ht j.le_succ)).symm

/-- Full-window volume, with the extra term computed entirely by decoding
successive quaternion marks at the primes. -/
theorem sextic_partition_min_eq (places : PlaceChoices) (t : ℕ → ℝ) (ht : Monotone t)
    (h0 : 0 ≤ t 0) (m N : ℕ) (hN : Real.exp (t m) < (N : ℝ)) :
    min (posBlock (t 0) (t m)) (negBlock (t 0) (t m)) =
      (∑ j ∈ range m, min (posBlock (t j) (t (j+1))) (negBlock (t j) (t (j+1)))) +
      joinCost (range m) (fun j => paintedBlockNet (paintedPath (sexticStep places))
        N (t j) (t (j+1))) := by
  have hStep (j : ℕ) (hj : j ∈ range m) := paintedBlockNet_eq_volumes places
    (a := t j) (b := t (j+1)) ((Real.exp_le_exp.mpr (ht (mem_range.mp hj))).trans_lt hN)
  unfold posBlock negBlock
  rw [side_partition 1 sextic_reading_measurable (fun _ => rfl) t ht h0 m,
    side_partition (-1) (g := fun u => -exactTraceReading u)
      sextic_reading_measurable.neg (fun u => abs_neg _) t ht h0 m,
    min_sum_eq_sum_min_add_excess]
  congr 1
  unfold joinCost
  congr 1
  · exact sum_congr rfl fun j hj => congrArg (fun d : ℝ => max d 0) (hStep j hj).symm
  · exact sum_congr rfl fun j hj => by
      simpa only [neg_sub] using congrArg (fun d : ℝ => max (-d) 0) (hStep j hj).symm

/-- An off-line class zero would force either the local minima or the
oppositely signed block excesses to exceed half the budget on every
sufficiently late window, for every ordered partition of that window. -/
theorem zero_forces_local_or_join (places : PlaceChoices) {κ δ : ℝ}
    (hκ : 0 < κ) (hκ1 : κ < 1) (hδ : 0 < δ) {w : ℂ}
    (hw : 1/2 + κ < w.re) (hz : discriminant23CharacterFold w = 0) :
    ∃ U₀ : ℝ, ∀ U ≥ U₀, ∀ (t : ℕ → ℝ) (m N : ℕ), Monotone t →
      t 0 = U → t m = (1 + δ)*U → Real.exp (t m) < (N : ℝ) →
      Real.exp (κ*U)/2 < (∑ j ∈ range m,
        min (posBlock (t j) (t (j+1))) (negBlock (t j) (t (j+1)))) ∨
      Real.exp (κ*U)/2 < joinCost (range m) (fun j =>
        paintedBlockNet (paintedPath (sexticStep places)) N (t j) (t (j+1))) := by
  obtain ⟨M, hM⟩ := discriminant23_offline_zero_forces_both_prime_areas hκ hκ1 hδ hw hz
  refine ⟨max M 0, fun U hU t m N ht ha hb hN => ?_⟩
  have hBig := hM U ((le_max_left M 0).trans hU)
  rw [← sextic_smaller_volume_eq_prime_area] at hBig
  change Real.exp (κ*U) < min (posBlock U ((1+δ)*U)) (negBlock U ((1+δ)*U)) at hBig
  have h0 : 0 ≤ t 0 := by rw [ha]; exact (le_max_right M 0).trans hU
  have joined := sextic_partition_min_eq places t ht h0 m N hN
  rw [ha, hb] at joined
  rw [joined] at hBig
  by_contra! h
  linarith only [h.1, h.2, hBig]

/-- The contrapositive uses cofinal cuts at a fixed relative width. It
requires no Dirichlet premise to exclude a zero of the class factor. -/
theorem classFold_ne_zero_of_cofinal_local_join (places : PlaceChoices) {κ δ : ℝ}
    (hκ : 0 < κ) (hκ1 : κ < 1) (hδ : 0 < δ)
    (hCuts : ∀ U₀ : ℝ, ∃ U ≥ U₀, ∃ (t : ℕ → ℝ) (m N : ℕ), Monotone t ∧
      t 0 = U ∧ t m = (1+δ)*U ∧ Real.exp (t m) < (N : ℝ) ∧
      (∑ j ∈ range m, min (posBlock (t j) (t (j+1))) (negBlock (t j) (t (j+1)))) ≤
        Real.exp (κ*U)/2 ∧
      joinCost (range m) (fun j =>
        paintedBlockNet (paintedPath (sexticStep places)) N (t j) (t (j+1))) ≤ Real.exp (κ*U)/2)
    {w : ℂ} (hw : 1/2 + κ < w.re) : discriminant23CharacterFold w ≠ 0 := by
  intro hz
  obtain ⟨M, hM⟩ := zero_forces_local_or_join places hκ hκ1 hδ hw hz
  obtain ⟨U,hU,t,m,N,ht,ha,hb,hN,hL,hJ⟩ := hCuts M
  exact (hM U hU t m N ht ha hb hN).elim (not_lt_of_ge hL) (not_lt_of_ge hJ)

open ArtinPrimitiveRootsConjecture Metric SuperZeta.StirlingCorrection

/-- Test the independent outside-in argument on the spectral disk. If the
class factor vanishes inside, every proposed strict uniform painted boundary
margin has an actual boundary point where it fails. -/
theorem zero_forces_painted_boundary_witness {D : Set ℂ} {Address : Type*}
    (hD : ∀ χ : DirichletCharacter ℂ 23, StripZerosOnLine χ.LFunction)
    (chart : D ≃ Address) {T margin : ℝ} {n : ℕ} {W : ℂ → ℂ}
    (hDisk : closedBall (dottieScaledRightCenter T n) (dottieScaledRadius n) ⊆ D)
    (hW : DifferentiableOn ℂ W (closedBall (dottieScaledRightCenter T n) (dottieScaledRadius n)))
    (hm : 0 < margin) {w : ℂ}
    (hw : w ∈ closedBall (dottieScaledRightCenter T n) (dottieScaledRadius n))
    (hz : discriminant23CharacterFold w = 0) :
    ∃ z, ∃ hs : z ∈ sphere (dottieScaledRightCenter T n) (dottieScaledRadius n),
      -margin < (W z * paintedCompletedQuotient (discriminant23QuadraticSubfield : Type)
        Discriminant23GaloisField chart (chart ⟨z, hDisk (sphere_subset_closedBall hs)⟩)).im := by
  by_contra! noWitness
  exact classFold_ne_zero_of_painted_dottie_boundary hD chart hDisk hW hm noWitness hw hz

/-- Select the disk at the candidate zero's own spectral height, then
obtain a boundary witness for every proposed strict test on that disk. -/
theorem zero_forces_painted_witness_at_own_height {D : Set ℂ} {Address : Type*}
    (hD : ∀ χ : DirichletCharacter ℂ 23, StripZerosOnLine χ.LFunction) (chart : D ≃ Address)
    {w : ℂ} (hlo : 1/2 < w.re) (hhi : w.re ≤ 127/128) (hz : discriminant23CharacterFold w = 0) :
    ∃ n : ℕ, let c := dottieScaledRightCenter (w.im + 1/512) n
             let r := dottieScaledRadius n
             w ∈ closedBall c r ∧ ∀ (hDisk : closedBall c r ⊆ D) (W : ℂ → ℂ) (margin : ℝ),
               DifferentiableOn ℂ W (closedBall c r) → 0 < margin →
               ∃ z, ∃ hs : z ∈ sphere c r,
                 -margin < (W z * paintedCompletedQuotient (discriminant23QuadraticSubfield : Type)
                   Discriminant23GaloisField chart (chart ⟨z, hDisk (sphere_subset_closedBall hs)⟩)).im := by
  obtain ⟨n,hn⟩ := dottieScaledRightDisk_covers hlo hhi
  exact ⟨n,hn,fun hDisk _ _ hW hm => zero_forces_painted_boundary_witness hD chart hDisk hW hm hn hz⟩

end
end PrimeHorn

#print axioms PrimeHorn.joinCost_eq_variation
#print axioms PrimeHorn.joinCost_neg
#print axioms PrimeHorn.joinCost_le_of_endpoint_envelope
#print axioms PrimeHorn.downward_run_telescopes
#print axioms PrimeHorn.sextic_side_integrable
#print axioms PrimeHorn.sextic_partition_min_eq
#print axioms PrimeHorn.zero_forces_local_or_join
#print axioms PrimeHorn.classFold_ne_zero_of_cofinal_local_join
#print axioms PrimeHorn.zero_forces_painted_boundary_witness
#print axioms PrimeHorn.zero_forces_painted_witness_at_own_height
