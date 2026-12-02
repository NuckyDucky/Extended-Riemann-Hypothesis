import PrimeHornPhaseCylinders
import PrimeHornDottieDepth

/-! What the order of the actual sextic marks can certify about the scalar cylinder. -/
namespace PrimeHorn

open FieldTarget Finset MeasureTheory Set SuperZetaResearch.LiuComparison

noncomputable section

/-- Number of labeled corners that change slots across one arithmetic step. -/
def movedCorners (before after : Equiv.Perm (Fin 3)) : ℕ :=
  (univ.filter fun j => before j ≠ after j).card

private theorem moved_eq_trace (before after : Equiv.Perm (Fin 3)) :
    (movedCorners before after : ℤ) - 2 = -s3StandardTrace (after * before⁻¹) := by
  have h : ∀ a b : Equiv.Perm (Fin 3),
      (movedCorners a b : ℤ) - 2 = -s3StandardTrace (b * a⁻¹) := by decide +kernel
  exact h before after

/-- The aggregate number of moving corners recovers precisely the single real weight,
including the case of a transposition. Positions are the actual consecutive poses. -/
theorem actual_weight_eq_moved (places : PlaceChoices) {p : ℕ} (hp : p.Prime) (h23 : p ≠ 23) :
    (orientedPrimeWeight places p).re =
      ((movedCorners (orderedPose (sexticStep places) p)
        (orderedPose (sexticStep places) (p+1)) : ℝ) - 2) * Real.log p := by
  have h := moved_eq_trace (orderedPose (sexticStep places) p)
    (orderedPose (sexticStep places) (p+1))
  have step : orderedPose (sexticStep places) (p+1) * (orderedPose (sexticStep places) p)⁻¹ =
      sexticStep places p := by simp [orderedPose, mul_assoc]
  rw [step] at h
  rw [orientedPrimeWeight_re, ← signedPrimeCoefficient_mul_log places,
    signedPrimeCoefficient, ite_eq_left ⟨hp,h23⟩, decodedPrimeTrace, readStep_on_path]
  congr 1
  exact_mod_cast h.symm

/-- A clockwise three-cycle followed by its inverse is an exact closed word.
Its two real contributions add, even if the imaginary contributions cancel. -/
theorem inverse_turn_pair (g : Equiv.Perm (Fin 3)) (hg : s3StandardTrace g = -1)
    (u v : ℝ) :
    g⁻¹ * g = 1 ∧
    -(s3StandardTrace g : ℝ)*u - (s3StandardTrace g⁻¹ : ℝ)*v = u+v ∧
    (cycleDirection g : ℝ)*u + (cycleDirection g⁻¹ : ℝ)*v =
      (cycleDirection g : ℝ)*(u-v) := by
  have invTrace : ∀ t : Equiv.Perm (Fin 3), s3StandardTrace t⁻¹ = s3StandardTrace t :=
    by decide +kernel
  rw [invTrace, hg, cycleDirection_inverse]
  simp
  ring

private theorem traceCount_growth (places : PlaceChoices) (k : ℤ) (m h : ℕ) :
    traceCount places k (m+h) ≤ traceCount places k m + h := by
  induction h with
  | zero => simp
  | succ h ih =>
    have hstep (n : ℕ) : traceCount places k (n+1) ≤ traceCount places k n + 1 := by
      classical
      unfold traceCount
      rw [range_add_one, filter_insert]
      split_ifs
      · exact card_insert_le _ _
      · omega
    exact (hstep (m+h)).trans (Nat.add_le_add_right ih 1)

/-- Each cycle supplies one token, each completely split prime supplies two.
By m+h, both lists have partners for every rank already present by m. -/
def ranksCaughtUp (places : PlaceChoices) (m h : ℕ) : Prop :=
  traceCount places (-1) m ≤ 2 * traceCount places 2 (m+h) ∧
  2 * traceCount places 2 m ≤ traceCount places (-1) (m+h)

theorem prefix_bound_of_ranksCaughtUp (places : PlaceChoices) {m h : ℕ}
    (hm : ranksCaughtUp places m h) :
    |(traceCount places (-1) m : ℝ) - 2 * traceCount places 2 m| ≤ 2*(h : ℝ) := by
  obtain ⟨hc,hs⟩ := hm
  have h1 := traceCount_growth places 2 m h
  have h3 := traceCount_growth places (-1) m h
  have ha : traceCount places (-1) m ≤ 2 * traceCount places 2 m + 2*h := by omega
  have hb : 2 * traceCount places 2 m ≤ traceCount places (-1) m + 2*h := by omega
  have ra : (traceCount places (-1) m : ℝ) ≤ 2 * traceCount places 2 m + 2*(h:ℝ) := by exact_mod_cast ha
  have rb : 2*(traceCount places 2 m : ℝ) ≤ traceCount places (-1) m + 2*(h:ℝ) := by exact_mod_cast hb
  exact abs_le.mpr ⟨by linarith, by linarith⟩

def HasRankWait (places : PlaceChoices) (β : ℝ) : Prop :=
  ∃ K ≥ (0 : ℝ), ∀ m : ℕ, ∃ h : ℕ, ranksCaughtUp places m h ∧ (h : ℝ) ≤ K*(m : ℝ)^β

theorem countError_of_rank_wait (places : PlaceChoices) {β : ℝ}
    (hw : HasRankWait places β) : HasFrobeniusCountError places β := by
  obtain ⟨K,hK,hw⟩ := hw
  apply (frobeniusCountError_iff_signed_prefix places β).2
  refine ⟨2*K, by positivity, fun m => ?_⟩
  obtain ⟨h,hh,hsize⟩ := hw m
  rw [signedPrimeCoefficient_sum_eq]
  linarith [prefix_bound_of_ranksCaughtUp places hh,
    show (2*K)*(m : ℝ)^β = 2*(K*(m : ℝ)^β) by ring]

/-- Quantifiers are explicit: for any requested positive κ a rank-wait exponent
1/2 + κ/2 suffices on this route. This also bounds both joins uniformly over cuts. -/
theorem joins_of_rank_wait (places : PlaceChoices) {κ : ℝ} (hκ : 0 < κ)
    (hw : HasRankWait places (1/2+κ/2)) :
    ∃ δ > (0 : ℝ), ∃ U₀ : ℝ, ∀ U ≥ U₀,
      ∀ (t : ℕ → ℝ) (m N : ℕ), Monotone t → t 0 = U → t m = (1+δ)*U →
        Real.exp (t m) < (N : ℝ) →
        joinCost (range m) (fun i => leftScoreNet places N (t i) (t (i+1))) ≤ Real.exp (κ*U) ∧
        joinCost (range m) (fun i => paintedBlockNet (paintedPath (sexticStep places)) N
          (t i) (t (i+1))) ≤ Real.exp (κ*U) :=
  marker_and_painted_joins_eventually_le_exp places (β := 1/2+κ/2)
    (by linarith) (by linarith) (countError_of_rank_wait places hw)

private def displayedCounts (m : ℕ) : ℕ × ℕ :=
  let ps := (primesBelow (m+1)).filter (· != 23)
  ((ps.filter fun p => cubicRootCount p == 0).length,
   2*(ps.filter fun p => cubicRootCount p == 3).length)

/-- Under the same explicit rank hypothesis, the entire unsigned volume on
the fixed log window [U, 3U/2] fits the budget, hence so does each side. -/
theorem total_volume_of_rank_wait (places : PlaceChoices) {κ : ℝ} (hκ : 0 < κ)
    (hw : HasRankWait places (1/2+κ/2)) :
    ∃ U₀ : ℝ, ∀ U ≥ U₀, posBlock U (3*U/2) + negBlock U (3*U/2) ≤ Real.exp (κ*U) := by
  obtain ⟨A,hA,h⟩ := exactTraceReading_le_of_class_counts places (β := 1/2+κ/2)
    (by linarith) (countError_of_rank_wait places hw)
  let K := A + 1
  have hK : 0 < K := by dsimp [K]; linarith
  have hgap : 0 < κ/4 := by linarith
  obtain ⟨V,hV⟩ := Filter.eventually_atTop.mp
    ((isLittleO_pow_exp_pos_mul_atTop 2 hgap).bound (inv_pos.mpr hK))
  refine ⟨max V 0,fun U hU => ?_⟩
  have hU₀ : 0 ≤ U := (le_max_right _ _).trans hU
  have hlim := hV U ((le_max_left _ _).trans hU)
  simp only [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg U), abs_of_pos (Real.exp_pos _)] at hlim
  have hs : K*U^2 ≤ Real.exp ((κ/4)*U) := by
    calc
      _ ≤ K*(K⁻¹*Real.exp ((κ/4)*U)) := mul_le_mul_of_nonneg_left hlim hK.le
      _ = _ := by rw [← mul_assoc,mul_inv_cancel₀ hK.ne',one_mul]
  let R := A*(3*U/2)*Real.exp (3*κ*U/4)
  have hEnv (u : ℝ) (hu : u ∈ Ioc U (3*U/2)) : |exactTraceReading u| ≤ R := by
    apply (h u (hU₀.trans hu.1.le)).trans
    apply mul_le_mul (mul_le_mul_of_nonneg_left hu.2 hA) _ (Real.exp_pos _).le
      (mul_nonneg hA (by linarith))
    apply Real.exp_le_exp.mpr
    nlinarith only [mul_nonneg hκ.le (sub_nonneg.mpr hu.2)]
  have hp := sextic_side_integrable sextic_reading_measurable (fun _ => rfl) hU₀ (b := 3*U/2)
  have hneg : Measurable (fun u => -exactTraceReading u) := sextic_reading_measurable.neg
  have hn := sextic_side_integrable hneg (fun u => abs_neg _) hU₀ (b := 3*U/2)
  rw [posBlock,negBlock,signed_disk_volume_eq sextic_reading_measurable,
    signed_disk_volume_eq hneg,integral_Icc_eq_integral_Ioc,
    integral_Icc_eq_integral_Ioc,← integral_add hp hn]
  calc
    _ ≤ ∫ _ in Ioc U (3*U/2), R := by
      apply setIntegral_mono_on (hp.add hn)
        (continuous_const.integrableOn_Icc.mono_set Ioc_subset_Icc_self) measurableSet_Ioc
      intro u hu
      change max (exactTraceReading u) 0 + max (-exactTraceReading u) 0 ≤ R
      have he := hEnv u hu
      rcases le_total 0 (exactTraceReading u) with hh | hh
      · simpa [max_eq_left hh,max_eq_right (neg_nonpos.mpr hh),abs_of_nonneg hh] using he
      · simpa [max_eq_right hh,max_eq_left (neg_nonneg.mpr hh),abs_of_nonpos hh] using he
    _ = (3/4*A*U^2)*Real.exp (3*κ*U/4) := by
      simp [Measure.real,Real.volume_Ioc,sub_nonneg.mpr (show U ≤ 3*U/2 by linarith),R]
      ring
    _ ≤ Real.exp ((κ/4)*U) * Real.exp (3*κ*U/4) := by
      apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
      apply le_trans _ hs
      exact mul_le_mul_of_nonneg_right (by dsimp [K]; linarith) (sq_nonneg U)
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

theorem cofinal_volumes_of_rank_wait (places : PlaceChoices)
    (h : ∀ ε : ℝ, 0 < ε → HasRankWait places (1/2 + ε)) : CofinalSexticVolumes := by
  intro κ hκ _hκ₁
  obtain ⟨v,hv⟩ := total_volume_of_rank_wait places hκ (h (κ/2) (by positivity))
  refine ⟨1/2,by norm_num,fun u => ⟨max u v,le_max_left _ _,?_⟩⟩
  let U := max u v
  have hsum := hv U (le_max_right _ _)
  have hneg : Measurable (fun u => -exactTraceReading u) := sextic_reading_measurable.neg
  have hn : 0 ≤ negBlock U (3*U/2) := by
    rw [negBlock, signed_disk_volume_eq hneg]
    exact integral_nonneg (fun _ => le_max_right _ _)
  change min (posBlock U ((1+1/2)*U)) (negBlock U ((1+1/2)*U)) ≤ _
  rw [show (1+1/2 : ℝ)*U = 3*U/2 by ring]
  exact (min_le_left _ _).trans (by linarith)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem display_rank_checkpoint :
    displayedCounts 167 = (14,6) ∧ displayedCounts 270 = (21,12) ∧
    displayedCounts 271 = (21,14) := by decide +kernel

theorem display_opposed_turns : cubicMove 139 = .reverseTurn ∧ cubicMove 151 = .turn := by
  decide +kernel

end
end PrimeHorn

#print axioms PrimeHorn.actual_weight_eq_moved
#print axioms PrimeHorn.inverse_turn_pair
#print axioms PrimeHorn.prefix_bound_of_ranksCaughtUp
#print axioms PrimeHorn.countError_of_rank_wait
#print axioms PrimeHorn.joins_of_rank_wait
#print axioms PrimeHorn.total_volume_of_rank_wait
#print axioms PrimeHorn.cofinal_volumes_of_rank_wait
#print axioms PrimeHorn.display_rank_checkpoint
#print axioms PrimeHorn.display_opposed_turns
