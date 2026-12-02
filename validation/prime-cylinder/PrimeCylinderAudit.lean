import CubicWeilPrimeTags
import CubicWeilThetaOrder193
import PrimeHornBlind151
import PrimeHornAllRanks
import PrimeHornCofinalAudit
import PrimeHornConjugateBoundary
import PrimeHornFlip829
import PrimeHornMirrorReadings
import PrimeHornNormWitness
import PrimeHornPrefixDeadlines
import PrimeHornPrefixSlab
import PrimeHornRankLi
import SexticBoxCriterion
import SexticGcdComparison
import ThetaPartnerBudget
import WeightedThetaPaint
import Lean.Util.CollectAxioms

/-! Consolidated checks for the discriminant −23 prime cylinder. -/
namespace PrimeHorn.CylinderAudit

open ArtinPrimitiveRootsConjecture DyadicPrimeWindow FieldTarget MeasureTheory NumberField Set
open SuperZetaResearch.Discriminant23SplitMass SuperZetaResearch.LiuComparison
open PrefixEnvelope
open private cubicRootCount_eq_filter from Discriminant23CutoffAudit
open private splitCodes splitCodes_eq from SexticTraceArea
open scoped Classical ComplexConjugate

/-- The residue loop used by the triangle and prefix search counts exactly the
roots in the prime field that occur in the splitting theorem. -/
theorem displayed_roots_eq_field_roots {p : ℕ} (hp : p.Prime) :
    cubicRootCount p = discriminant23CubicRootCount p := by
  let : NeZero p := ⟨hp.ne_zero⟩
  let good := fun x : ℕ => (x^3 + p - (x+1)) % p == 0
  let xs := (List.range p).filter good
  have mem (x : ℕ) : x ∈ xs.toFinset ↔
      x < p ∧ (x : ZMod p)^3 - x - 1 = 0 := by
    simp only [xs, List.mem_toFinset, List.mem_filter, List.mem_range, good, beq_iff_eq]
    apply and_congr_right
    intro hx
    have hle : x+1 ≤ x^3+p := by omega
    rw [← Nat.dvd_iff_mod_eq_zero, ← ZMod.natCast_eq_zero_iff,
      Nat.cast_sub hle, Nat.cast_add, Nat.cast_pow, ZMod.natCast_self, Nat.cast_add_one]
    simp [sub_sub]
  change xs.length = _
  rw [← List.toFinset_card_of_nodup (List.nodup_range.filter good), cubicRootCount_eq_filter hp]
  apply Finset.card_bij (s := xs.toFinset) (fun (x : ℕ) _ => (x : ZMod p))
  · intro x hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ((mem x).mp hx).2⟩
  · intro x hx y hy hxy
    simpa only [ZMod.val_natCast_of_lt ((mem x).mp hx).1,
      ZMod.val_natCast_of_lt ((mem y).mp hy).1] using congrArg ZMod.val hxy
  · intro a ha
    exact ⟨a.val, (mem _).mpr ⟨ZMod.val_lt a, by
      rw [ZMod.natCast_zmod_val]
      exact (Finset.mem_filter.mp ha).2⟩, ZMod.natCast_zmod_val a⟩

/-- Three roots in the displayed loop are precisely the eligible green primes.
This also covers the ramified input in the executable classification. -/
theorem displayed_three_iff_eligible_green {p : ℕ} (hp : p.Prime) :
    cubicRootCount p = 3 ↔ Eligible p ∧ Green p := by
  rw [displayed_roots_eq_field_roots hp, ← sexticPrimeCodeCount_eq_rootCount hp]
  have h := Finset.ext_iff.mp (splitCodes_eq p) p
  simpa [splitCodes, relativeGoodSplitPrimes, Nat.mem_primesLE, hp, Eligible, Green] using h

/-- At every unramified prime the ordered quaternion trace is the executable
cubic root count minus one. This identifies the cut used for every green rank. -/
theorem painted_trace_eq_displayed_roots_sub_one (P : PlaceChoices) {p : ℕ}
    (hp : p.Prime) (h23 : p ≠ 23) :
    (decodedPrimeTrace P p : ℝ) = (cubicRootCount p : ℝ) - 1 := by
  have h := (relativeGoodPrimeScore_eq_twice_classLogWeight p).symm.trans
    (sextic_prime_score_from_theta_codes hp h23)
  rw [← signedPrimeCoefficient_mul_log P p, signedPrimeCoefficient, ite_eq_left ⟨hp,h23⟩,
    sexticPrimeCodeCount_eq_rootCount hp, ← displayed_roots_eq_field_roots hp] at h
  have hl : Real.log (p : ℝ) ≠ 0 := (Real.log_pos (by exact_mod_cast hp.one_lt)).ne'
  have hz : ((decodedPrimeTrace P p : ℝ) - ((cubicRootCount p : ℝ)-1)) *
      Real.log p = 0 := by linarith only [h]
  exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right hl)

/-- The test used to cut the cylinder is exactly complete splitting among
eligible primes, including the exclusion of the ramified prime at 23. -/
theorem green_cut_iff_actual_green (P : PlaceChoices) {p : ℕ} (hp : p.Prime) :
    AllRanks.greenStep P p ↔ Eligible p ∧ Green p := by
  rw [← displayed_three_iff_eligible_green hp]
  by_cases ram : p = 23
  · subst p
    have bad : cubicRootCount 23 ≠ 3 := by decide +kernel
    simp [AllRanks.greenStep, bad]
  have hTrace := painted_trace_eq_displayed_roots_sub_one P hp ram
  constructor
  · rintro ⟨_,h⟩
    have htrace : (decodedPrimeTrace P p : ℝ) = 2 := by exact_mod_cast h
    have hroots : (cubicRootCount p : ℝ) = 3 := by linarith only [hTrace,htrace]
    exact_mod_cast hroots
  · intro h
    refine ⟨⟨hp,ram⟩,?_⟩
    have hroots : (cubicRootCount p : ℝ) = 3 := by exact_mod_cast h
    have htrace : (decodedPrimeTrace P p : ℝ) = 2 := by linarith only [hTrace,hroots]
    exact_mod_cast htrace

/-- The five through-151 cofactors from the ordered differences, together with
the two prefix primes, certify seven distinct eligible green primes by 307. -/
theorem seven_semantic_greens_by_307 :
    let s : Finset ℕ := {59,101,167,173,211,223,307}
    s.card = 7 ∧ ∀ p ∈ s, p ≤ 307 ∧ Eligible p ∧ Green p := by
  dsimp only
  have h : ∀ p ∈ ({59,101,167,173,211,223,307} : Finset ℕ),
      p ≤ 307 ∧ p.Prime ∧ cubicRootCount p = 3 := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with h|h|h|h|h|h|h <;> subst p <;> decide +kernel
  refine ⟨by decide +kernel, fun p hp => ?_⟩
  obtain ⟨hle, hprime, hc⟩ := h p hp
  exact ⟨hle, (displayed_three_iff_eligible_green hprime).mp hc⟩

/-- The all-rank deadline route supplies both separate certificate budgets.
Each side may subsequently be used on its own. -/
theorem both_marked_budgets_of_rank_wait (places : PlaceChoices) (m : ℕ)
    (h : ∀ ε : ℝ, 0 < ε → HasRankWait places (1/2+ε)) :
    CofinalMarkedBudget true m ∧ CofinalMarkedBudget false m := by
  have side (b : Bool) : CofinalMarkedBudget b m := by
    apply (markedBudget_iff_side b m).mpr
    intro κ hκ _
    obtain ⟨v,hv⟩ := total_volume_of_rank_wait places hκ (h (κ/2) (by positivity))
    refine ⟨1/2,by norm_num,fun t => ⟨max t v,le_max_left _ _,?_⟩⟩
    let U := max t v
    have hs := hv U (le_max_right _ _)
    have hm : Measurable exactTraceReading := by
      rw [funext exactTraceReading_eq]
      exact discriminant23_classFactor_primeWindow_poleData.meas
    have hn : Measurable (fun u => -exactTraceReading u) := hm.neg
    have hneg : 0 ≤ negBlock U (3*U/2) := by
      rw [negBlock, signed_disk_volume_eq hn]
      exact integral_nonneg (fun _ => le_max_right _ _)
    have hpos : 0 ≤ posBlock U (3*U/2) := by
      rw [posBlock, signed_disk_volume_eq hm]
      exact integral_nonneg (fun _ => le_max_right _ _)
    have he : (1+1/2 : ℝ)*U = 3*U/2 := by ring
    cases b
    · change negativeVolume (1/2) U ≤ Real.exp (κ*U)
      have ha : negBlock U (3*U/2) ≤ _ := (le_add_of_nonneg_left hpos).trans hs
      simpa only [negativeVolume, windowPositiveArea, neg_zero, zero_mul, Real.exp_zero, mul_one,
        negBlock, signed_disk_volume_eq hn, he] using ha
    · change positiveVolume (1/2) U ≤ Real.exp (κ*U)
      have ha : posBlock U (3*U/2) ≤ _ := (le_add_of_nonneg_right hneg).trans hs
      simpa only [positiveVolume, windowPositiveArea, neg_zero, zero_mul, Real.exp_zero, mul_one,
        posBlock, signed_disk_volume_eq hm, he] using ha
  exact ⟨side true, side false⟩

/-- Marks of one class bound the whole all-rank partition, even if its smaller
side changes from rank to rank. Soundness suffices for this pointwise estimate. -/
theorem all_rank_area_le_marked_envelope (P : PlaceChoices)
    (side : Bool) (m : ℕ) (s : Finset ℕ) (sound : validMarks side s)
    {δ U : ℝ} (hδ : 0 < δ) (hU : 0 ≤ U) :
    AllRanks.area P U ((1+δ)*U) ≤ windowPositiveArea (envelopeReading side m s) 0 δ U := by
  rw [AllRanks.area_eq_sextic_volume P hδ hU, sextic_smaller_volume_eq_exact_area]
  change min (positiveVolume δ U) (negativeVolume δ U) ≤ _
  cases side
  · exact (min_le_right _ _).trans (chosen_side_volume_le false m s sound δ U)
  · exact (min_le_left _ _).trans (chosen_side_volume_le true m s sound δ U)

/-- On an interval reaching twice its starting cutoff, the numerical
squared-gap ceiling itself exceeds a square-root or smaller power of the
starting cutoff. The inequality compares the upper bound with the budget. -/
theorem whole_window_gap_ceiling_gt_budget {p q κ : ℝ} (hp : 1 ≤ p)
    (hq : 2*p ≤ q) (hlog : 1 ≤ Real.log q) (hk : κ ≤ 1/2) :
    p^κ < 2 * Real.log q * (q-p)^2 / (p * Real.sqrt p) := by
  have hp0 : 0 < p := by linarith
  have hpow : p^κ ≤ Real.sqrt p := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hp hk
  apply lt_of_le_of_lt hpow
  apply (lt_div_iff₀ (mul_pos hp0 (Real.sqrt_pos.mpr hp0))).mpr
  have hid : Real.sqrt p * (p * Real.sqrt p) = p^2 := by
    calc Real.sqrt p * (p * Real.sqrt p) = p * (Real.sqrt p)^2 := by ring
         _ = p^2 := by rw [Real.sq_sqrt hp0.le]; ring
  rw [hid]
  have gap : p^2 ≤ (q-p)^2 := pow_le_pow_left₀ hp0.le (by linarith) 2
  nlinarith only [gap, mul_le_mul_of_nonneg_right hlog (sq_nonneg (q-p)), sq_pos_of_pos hp0]

/-- The actual single-block drift ceiling, with both rounded endpoints,
exceeds the target on every window with U ≥ 2 and δU ≥ 1. -/
theorem gap_ceiling_gt_cofinal_budget {δ U κ : ℝ} (hU : 2 ≤ U)
    (hwide : 1 ≤ δ*U) (hk : κ ≤ 1/2) :
    Real.exp (κ*U) < blockDriftBound U ((1+δ)*U) := by
  let b := (1+δ)*U
  have hwidth : 1 ≤ b-U := by dsimp [b]; linarith only [hwide]
  have hUb : U ≤ b := by linarith
  have hp : 2 ≤ Real.exp U := by linarith [Real.add_one_le_exp U]
  have hL : 2 ≤ Real.exp (δ*U) := by linarith [Real.add_one_le_exp (δ*U)]
  have hq : 2*Real.exp U ≤ Real.exp b := by
    dsimp [b]
    rw [add_mul, one_mul, Real.exp_add, mul_comm 2]
    exact mul_le_mul_of_nonneg_left hL (Real.exp_pos U).le
  let gap : ℝ := ((⌈Real.exp b⌉₊ - ⌈Real.exp U⌉₊ : ℕ) : ℝ)
  have hGap : Real.exp U / 2 < gap := by
    dsimp [gap]
    rw [Nat.cast_sub (Nat.ceil_mono (Real.exp_le_exp.mpr hUb))]
    linarith [Nat.le_ceil (Real.exp b), Nat.ceil_lt_add_one (Real.exp_pos U).le]
  have hg0 : 0 ≤ gap := by dsimp [gap]; positivity
  have hB : (2:ℝ) ≤ 2*b := by linarith
  have hprod : 0 ≤ gap * (2*b) := mul_nonneg hg0 (by linarith)
  have run : Real.exp U < (b-U) * (gap * (2*b)) := by
    linarith only [hGap, mul_le_mul_of_nonneg_left hB hg0,
      mul_le_mul_of_nonneg_right hwidth hprod]
  have hexp : Real.exp (κ*U) ≤ Real.exp (U/2) := by
    apply Real.exp_le_exp.mpr
    linarith only [mul_le_mul_of_nonneg_right hk (show 0 ≤ U by linarith)]
  apply lt_of_le_of_lt hexp
  calc Real.exp (U/2) = Real.exp U * Real.exp (-(1/2:ℝ)*U) := by
         rw [← Real.exp_add]; congr 1; ring
       _ < (b-U) * (gap * (2*b)) * Real.exp (-(1/2:ℝ)*U) :=
         mul_lt_mul_of_pos_right run (Real.exp_pos _)
       _ = blockDriftBound U ((1+δ)*U) := by dsimp [blockDriftBound,gap,b]; ring

/-- Cofinal control of the joined ranks gives a strict boundary on every
Dottie disk for the class factor, at every real height and every depth. -/
theorem all_dottie_boundaries_of_cofinal_rank_area (P : PlaceChoices)
    (h : AllRanks.CofinalGreenRankArea P) : ∀ n T, HasSexticDottieBoundary n T := by
  apply sextic_all_dottie_boundaries_iff_class_zeros_on_line.mpr
  have area := cofinal_sextic_volume_iff_area.mp ((AllRanks.cofinal_green_rank_area_iff P).mp h)
  have sides := sextic_cofinal_iff_one_fixed_side.mp area
  have right (w : ℂ) (hl : 1/2 < w.re) (hu : w.re < 1) : discriminant23CharacterFold w ≠ 0 := by
    let κ := (w.re - 1/2)/2
    have hk : 0 < κ := by dsimp [κ]; linarith
    have hk' : κ < 1/2 := by dsimp [κ]; linarith
    apply classFold_ne_zero_of_one_sided_budget hk (by linarith : κ < 1)
      (sides.imp (fun plus => plus κ hk hk') (fun minus => minus κ hk hk'))
    dsimp [κ]; linarith
  intro w h0 h1 hz
  rcases lt_trichotomy w.re (1/2 : ℝ) with left | eq | gt
  · have reflRe : (1 - conj w).re = 1 - w.re := by simp
    have reflZero : discriminant23CharacterFold (1 - conj w) = 0 := by
      rw [discriminant23_characterFold_same_height_reflection, hz, map_zero]
    exact (right (1 - conj w) (by rw [reflRe]; linarith) (by rw [reflRe]; linarith) reflZero).elim
  · exact eq
  · exact (right w gt h1 hz).elim

/-- The same rank area proves the full sextic assertion with the quadratic
base assertion supplied. -/
theorem sexticRH_of_cofinal_rank_area (P : PlaceChoices)
    (hBase : DedekindZetaRH (discriminant23QuadraticSubfield : Type))
    (h : AllRanks.CofinalGreenRankArea P) : DedekindZetaRH Discriminant23GaloisField := by
  apply (discriminant23_dedekindRH_iff_character hBase).mpr
  exact sextic_all_dottie_boundaries_iff_class_zeros_on_line.mp
    (all_dottie_boundaries_of_cofinal_rank_area P h)

/-- The published rational Dirichlet statement enters this rank-area route
only through its specialization to the characters of modulus 23. -/
theorem sexticRH_of_rational_dirichlet_and_rank_area (P : PlaceChoices)
    (hD : ∀ (m : ℕ) [NeZero m] (χ : DirichletCharacter ℂ m), StripZerosOnLine χ.LFunction)
    (h : AllRanks.CofinalGreenRankArea P) : DedekindZetaRH Discriminant23GaloisField :=
  sextic_rh_of_cofinal_volumes (hD 23) ((AllRanks.cofinal_green_rank_area_iff P).mp h)

/-- An explicit rule choosing marks for each window can be substituted directly.
Soundness and the estimate for its output are separate proof arguments. -/
theorem sexticRH_of_certifying_rule
    (hBase : DedekindZetaRH (discriminant23QuadraticSubfield : Type))
    (side : Bool) (m : ℕ) (marks : ℝ → ℝ → Finset ℕ)
    (sound : ∀ δ U, validMarks side (marks δ U))
    (budget : AllBudgets (fun δ U =>
      windowPositiveArea (envelopeReading side m (marks δ U)) 0 δ U)) :
    DedekindZetaRH Discriminant23GaloisField := by
  apply sexticRH_of_base_and_one_marked_side hBase side m
  intro κ hκ hκ'
  obtain ⟨δ,hδ,good⟩ := budget κ hκ hκ'
  refine ⟨δ,hδ,fun t => ?_⟩
  obtain ⟨U,hU,hsize⟩ := good t
  exact ⟨U,hU,marks δ U,sound δ U,hsize⟩

end PrimeHorn.CylinderAudit

#print axioms PrimeHorn.CylinderAudit.displayed_roots_eq_field_roots
#print axioms PrimeHorn.CylinderAudit.displayed_three_iff_eligible_green
#print axioms PrimeHorn.CylinderAudit.painted_trace_eq_displayed_roots_sub_one
#print axioms PrimeHorn.CylinderAudit.green_cut_iff_actual_green
#print axioms PrimeHorn.CylinderAudit.seven_semantic_greens_by_307
#print axioms PrimeHorn.CylinderAudit.both_marked_budgets_of_rank_wait
#print axioms PrimeHorn.CylinderAudit.all_rank_area_le_marked_envelope
#print axioms PrimeHorn.CylinderAudit.whole_window_gap_ceiling_gt_budget
#print axioms PrimeHorn.CylinderAudit.gap_ceiling_gt_cofinal_budget
#print axioms PrimeHorn.CylinderAudit.all_dottie_boundaries_of_cofinal_rank_area
#print axioms PrimeHorn.CylinderAudit.sexticRH_of_cofinal_rank_area
#print axioms PrimeHorn.CylinderAudit.sexticRH_of_rational_dirichlet_and_rank_area
#print axioms PrimeHorn.CylinderAudit.sexticRH_of_certifying_rule

open Lean in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let modules : Array Name := #[
    `CubicWeilGroupedScale,
    `CubicWeilGroupedVacuum,
    `CubicWeilPrimeTags,
    `CubicWeilThetaOrder193,
    `DedekindCenteredPrimeArea,
    `DedekindDiscriminant23DirichletReduction,
    `DedekindDiscriminant23DottieReading,
    `Discriminant23PrimeArea,
    `Discriminant23PrimeAreaClosure,
    `DyadicPrimeBox,
    `PrimeHorn,
    `PrimeHornAllRanks,
    `PrimeHornBlind151,
    `PrimeHornCofinalAudit,
    `PrimeHornConjugateBoundary,
    `PrimeHornCoordinates,
    `PrimeHornCrossingGaps,
    `PrimeHornCrossings,
    `PrimeHornDottieDepth,
    `PrimeHornFlip829,
    `PrimeHornFlipData,
    `PrimeHornFrobenius,
    `PrimeHornFrobeniusCountBound,
    `PrimeHornMarkOrderBound,
    `PrimeHornMarkerQuadrature,
    `PrimeHornMirrorReadings,
    `PrimeHornNormWitness,
    `PrimeHornOrderedPath,
    `PrimeHornOutsideIn,
    `PrimeHornPhaseCylinders,
    `PrimeHornPrefixDeadlines,
    `PrimeHornPrefixEnvelope,
    `PrimeHornPrefixForms,
    `PrimeHornPrefixSlab,
    `PrimeHornRankArrivals,
    `PrimeHornRankLi,
    `PrimeHornSexticVolume,
    `PrimeHornSexticWindow,
    `PrimeHornVolume,
    `PrimeHornWindowBounds,
    `PrimeWindowDenominator,
    `PrimitiveThetaMinors,
    `SexticBoxCriterion,
    `SexticExactTraceWindow,
    `SexticFrobeniusGram,
    `SexticGcdComparison,
    `SexticThetaRoot,
    `SexticThetaWindow,
    `SexticTraceArea,
    `SexticTraceAverage,
    `SexticTraceLogWindow,
    `SexticTracePrime,
    `ThetaPartnerBudget,
    `WeightedThetaPaint]
  for modName in modules do
    let some idx := env.getModuleIdx? modName | throwError "missing audited module {modName}"
    let mut count := 0
    for n in env.header.moduleData[idx]!.constNames do
      if let some (.thmInfo _) := env.find? n then
        for ax in ← Lean.collectAxioms n do
          unless allowed.contains ax do
            throwError "{n} in {modName} uses {ax}"
        count := count + 1
    IO.println s!"AUDIT_MODULE {modName} {count}"
  let mut ownCount := 0
  for (n, ci) in env.constants.map₂.toList do
    if let .thmInfo _ := ci then
      for ax in ← Lean.collectAxioms n do
        unless allowed.contains ax do
          throwError "{n} in PrimeCylinderAudit uses {ax}"
      ownCount := ownCount + 1
  IO.println s!"AUDIT_CURRENT PrimeCylinderAudit {ownCount}"

