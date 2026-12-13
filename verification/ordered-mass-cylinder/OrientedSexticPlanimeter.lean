import PrimeHornPhaseCylinders
import CylinderPlanimeter
import CylinderPaintedPrimeWindows
import PrimeHornFlip829
import SexticThetaRoot

/-! Planimeter edges for the arithmetic complex reading and the original 829 fixture. -/

namespace PrimeHorn.Planimeter

open Finset FieldTarget DyadicPrimeWindow InnerPaint Flip829
open Set (Ioc indicator_of_mem indicator_of_notMem)
open SuperZetaResearch.Discriminant23SplitMass
open scoped Classical ComplexConjugate
open private discriminant23_not_dvd_discr from Discriminant23CubicRootTrace

noncomputable section

def complexEdge (z w : ℂ) : ℝ := edge (z.re, z.im) (w.re, w.im)

/-- The actual complex reading has zero edge while only its radial factor changes. -/
theorem oriented_radial_edge (P : PlaceChoices) (N : ℕ) (u v : ℝ)
    (hActive : ∀ p ∈ range N, orientedPrimeWeight P p ≠ 0 →
      (u ∈ Ioc (Real.log p) (Real.log (2 * (p : ℝ))) ↔
        v ∈ Ioc (Real.log p) (Real.log (2 * (p : ℝ))))) :
    complexEdge (orientedSexticReading P N u) (orientedSexticReading P N v) = 0 := by
  rw [orientedSexticReading_same_shell P N u v hActive]
  simp only [complexEdge, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, add_zero]
  simpa only [one_mul] using radial_edge
    ((orientedSexticReading P N u).re, (orientedSexticReading P N u).im) 1 (Real.exp (-(v-u)/2))

/-- Reversing the sign of the imaginary coordinate reverses every oriented edge. -/
theorem complexEdge_conj (z w : ℂ) : complexEdge (conj z) (conj w) = -complexEdge z w := by
  simp only [complexEdge, Complex.conj_re, Complex.conj_im, edge]
  ring

/-- The unnormalized field reading in the cutoff cell `m < exp u ≤ m+1`. -/
def orientedCellMass (P : PlaceChoices) (m : ℕ) : ℂ :=
  ∑ p ∈ cellIndices m, orientedPrimeWeight P p

theorem oriented_reading_eq_cell_mass (P : PlaceChoices) {m N : ℕ} {u : ℝ} (hmN : m < N)
    (hu : Real.exp u ∈ Ioc (m : ℝ) ((m + 1 : ℕ) : ℝ)) :
    orientedSexticReading P N u = (Real.exp (-(1/2 : ℝ) * u) : ℂ) * orientedCellMass P m := by
  have hset : (range N).filter (fun p ↦ p ∈ cellIndices m) = cellIndices m := by
    ext p
    rw [mem_filter, mem_range, and_iff_right_iff_imp]
    exact fun h ↦ (Nat.lt_succ_iff.mp (mem_range.mp (mem_filter.mp h).1)).trans_lt hmN
  rw [orientedSexticReading, orientedCellMass, ← hset, sum_filter, Finset.mul_sum]
  apply sum_congr rfl
  intro p _
  by_cases hp0 : p = 0
  · subst p
    have hz : orientedPrimeWeight P 0 = 0 := by
      apply Complex.ext <;> simp [orientedPrimeWeight, pathLogWeight]
    simp [hz]
  have hp : (0 : ℝ) < p := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hp0)
  have hp2 : 0 < 2 * (p : ℝ) := mul_pos (by norm_num) hp
  have hcell : p ∈ cellIndices m ↔ p ≤ m ∧ m < 2 * p := by
    simp [cellIndices]
  have hmember : u ∈ Ioc (Real.log p) (Real.log (2 * (p : ℝ))) ↔ p ∈ cellIndices m := by
    rw [Set.mem_Ioc, Real.log_lt_iff_lt_exp hp, Real.le_log_iff_exp_le hp2, hcell]
    have hlo := hu.1
    have hhi := hu.2
    constructor
    · rintro ⟨h1, h2⟩
      have hp' : p < m + 1 := by exact_mod_cast h1.trans_le hhi
      have hm' : m < 2 * p := by exact_mod_cast hlo.trans_le h2
      exact ⟨Nat.lt_succ_iff.mp hp', hm'⟩
    · rintro ⟨h1, h2⟩
      have h1' : (p : ℝ) ≤ m := by exact_mod_cast h1
      have h2' : ((m + 1 : ℕ) : ℝ) ≤ 2 * p := by exact_mod_cast h2
      exact ⟨h1'.trans_lt hlo, hhi.trans h2'⟩
  by_cases h : p ∈ cellIndices m
  · rw [indicator_of_mem (hmember.mpr h), ite_eq_left h]
  · rw [indicator_of_notMem (fun hu ↦ h (hmember.mp hu)), ite_eq_right h, mul_zero]

set_option maxRecDepth 8192 in
private theorem sexticWeight829 (P : PlaceChoices) :
    orientedPrimeWeight P 829 = ⟨-2 * Real.log 829, 0⟩ := by
  have hp : Nat.Prime 829 := by norm_num
  have h23 : (829 : ℕ) ≠ 23 := by decide
  have hcount : sexticPrimeCodeCount 829 = 3 := by
    have h : 829 ∈ ({821,829,853} : Finset ℕ) := by simp
    rw [← Flip829.fixed_primes_821_to_853] at h
    exact (mem_filter.mp h).2.2
  have hroot := (sexticPrimeCodeCount_eq_rootCount hp).symm.trans hcount
  let F23 := (discriminant23QuadraticSubfield : Type)
  let L23 := Discriminant23GaloisField
  let : Algebra.IsQuadraticExtension ℚ F23 := ⟨discriminant23QuadraticSubfield_finrank⟩
  have hdisc := discriminant23_not_dvd_discr hp h23
  have hindicators := discriminant23CubicRootCount_eq_split_indicators hp h23
  rw [hroot] at hindicators
  have hL : rationalPrimeSplitsCompletely L23 829 := by
    by_contra hn
    rw [ite_eq_right hn] at hindicators
    split_ifs at hindicators <;> norm_num at hindicators
  have hF := rationalPrimeSplitsCompletely_of_tower F23 L23 hp hdisc.1 hdisc.2 hL
  have hscore := relativeGoodPrimeScore_eq_twice_classLogWeight 829
  rw [relativeGoodPrimeScore, ite_eq_left ⟨hp, hdisc⟩,
    relativeDedekindPrimeScore_of_splitTower F23 L23 hp hdisc.1 hdisc.2,
    ite_eq_left hF, ite_eq_left hL, discriminant23QuadraticSubfield_finrank,
    discriminant23_galois_field_finrank] at hscore
  norm_num at hscore
  have hweight : discriminant23PrimeLogWeight 829 = -2 * Real.log 829 := by
    linarith only [hscore]
  have htrace := sextic_weight_from_action hp h23 (P 829 hp)
  rw [hweight] at htrace
  have hlog : Real.log 829 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  have ht := mul_right_cancel₀ hlog htrace
  have ha : s3StandardTrace ((P 829 hp).action) = 2 := by
    exact_mod_cast (show (s3StandardTrace ((P 829 hp).action) : ℝ) = 2 by linarith only [ht])
  apply Complex.ext
  · exact (orientedPrimeWeight_re P 829).trans hweight
  · simp [orientedPrimeWeight, hp, h23, sexticStep, cycleDirection, ha]

/-- At 829 the field's real mass jumps and its imaginary mass stays fixed, for every place choice. -/
theorem oriented_cell_jump_829 (P : PlaceChoices) :
    orientedCellMass P 829 = orientedCellMass P 828 + ⟨-2 * Real.log 829, 0⟩ := by
  have h : cellIndices 829 = insert 829 (cellIndices 828) := by
    ext p
    simp only [cellIndices, mem_filter, mem_range, mem_insert]
    omega
  have hn : 829 ∉ cellIndices 828 := by simp [cellIndices]
  rw [orientedCellMass, h, Finset.sum_insert hn, sexticWeight829, add_comm]
  rfl

/-- Use one common normalization at the jump so both vertices sit at `log 829`. -/
def normalizedEdgeAt829 (z w : ℂ) : ℝ :=
  let t := Real.exp (-(Real.log 829) / 2)
  complexEdge (t * z) (t * w)

private theorem normalized_split_edge (x y : ℝ) :
    normalizedEdgeAt829 ⟨x, y⟩ ⟨x - 2 * Real.log 829, y⟩ = y * Real.log 829 / 829 := by
  let t := Real.exp (-(Real.log 829) / 2)
  have ht : t ^ 2 = (829 : ℝ)⁻¹ := by
    dsimp only [t]
    rw [sq, ← Real.exp_add, show -(Real.log 829) / 2 + -(Real.log 829) / 2 = -Real.log 829 by ring,
      Real.exp_neg, Real.exp_log (by norm_num)]
  simp only [normalizedEdgeAt829,
    complexEdge, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, add_zero]
  rw [split_entry, ht]
  ring

/-- The exact field edge uses the incoming imaginary mass with the chosen place labels. -/
theorem oriented_edge_829 (P : PlaceChoices) :
    normalizedEdgeAt829 (orientedCellMass P 828) (orientedCellMass P 829) =
      (orientedCellMass P 828).im * Real.log 829 / 829 := by
  rw [oriented_cell_jump_829]
  generalize orientedCellMass P 828 = z
  obtain ⟨x, y⟩ := z
  change normalizedEdgeAt829 ⟨x, y⟩ ⟨x + -2 * Real.log 829, y + 0⟩ = _
  simpa only [add_zero, sub_eq_add_neg, neg_mul] using normalized_split_edge x y

/-- The original signed-direction fixture is in raw log-mass units without the `√3` factor. -/
def fixtureCellMass (m : ℕ) : ℂ := ⟨scalarScore m, signedDirection m⟩

theorem fixture_jump_829 : (fixtureCellMass 829).re - (fixtureCellMass 828).re = -2 * Real.log 829 ∧
    (fixtureCellMass 829).im - (fixtureCellMass 828).im = 0 := by
  change scalarScore 829 - scalarScore 828 = _ ∧ signedDirection 829 - signedDirection 828 = _
  refine ⟨?_, by rw [direction_unchanged_829, sub_self]⟩
  unfold scalarScore productAt
  change Real.log ((∏ p ∈ activeTurns 829, p : ℕ) : ℝ) -
    2 * Real.log ((∏ p ∈ activeFixed 829, p : ℕ) : ℝ) -
    (Real.log ((∏ p ∈ activeTurns 828, p : ℕ) : ℝ) -
      2 * Real.log ((∏ p ∈ activeFixed 828, p : ℕ) : ℝ)) = _
  rw [active_829.1, active_829.2.1, Finset.prod_insert active_829.2.2, Nat.cast_mul]
  have h := Flip829.product_comparisons (⟨7, by decide⟩ : Fin 32)
  have hF : 0 < (∏ p ∈ activeFixed 828, p : ℕ) := h.1
  rw [Real.log_mul (by norm_num) (Nat.cast_ne_zero.mpr hF.ne')]
  ring

theorem fixture_edge_829 : normalizedEdgeAt829 (fixtureCellMass 828) (fixtureCellMass 829) =
    signedDirection 828 * Real.log 829 / 829 := by
  have hx : scalarScore 829 = scalarScore 828 - 2 * Real.log 829 := by
    have h := fixture_jump_829.1
    change scalarScore 829 - scalarScore 828 = _ at h
    linarith only [h]
  unfold fixtureCellMass
  rw [hx, direction_unchanged_829]
  exact normalized_split_edge (scalarScore 828) (signedDirection 828)

/-- Agreement with the displayed orientation at each active index gives the bridge
from the original normal-line units to the standard complex plane. -/
theorem oriented_edge_829_eq_fixture_of_mark_agreement (P : PlaceChoices)
    (hmark : ∀ p ∈ cellIndices 828,
      (if p.Prime ∧ p ≠ 23 then (cycleDirection (sexticStep P p) : ℝ) else 0) =
        if p ∈ activeTurns 828 then (if cubicMove p = .turn then 1 else -1) else 0) :
    normalizedEdgeAt829 (orientedCellMass P 828) (orientedCellMass P 829) =
      Real.sqrt 3 * normalizedEdgeAt829 (fixtureCellMass 828) (fixtureCellMass 829) := by
  have hs : activeTurns 828 ⊆ cellIndices 828 := by
    intro p hp
    obtain ⟨_, hle, hl⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_iff.mpr hle), hl⟩
  have hfilter : (cellIndices 828).filter (fun p ↦ p ∈ activeTurns 828) = activeTurns 828 := by
    ext p
    rw [mem_filter]
    exact ⟨And.right, fun hp ↦ ⟨hs hp, hp⟩⟩
  have hy : (orientedCellMass P 828).im = Real.sqrt 3 * signedDirection 828 := by
    rw [orientedCellMass, Complex.im_sum, signedDirection, Finset.mul_sum]
    rw [← hfilter, Finset.sum_filter]
    apply sum_congr rfl
    intro p hp
    have h : (orientedPrimeWeight P p).im = Real.sqrt 3 *
        (if p.Prime ∧ p ≠ 23 then (cycleDirection (sexticStep P p) : ℝ) else 0) * Real.log p := by
      by_cases h : p.Prime ∧ p ≠ 23 <;> simp [orientedPrimeWeight, h]
    rw [h, hmark p hp]
    by_cases hactive : p ∈ activeTurns 828 <;> simp [hactive]
  rw [oriented_edge_829, fixture_edge_829, hy]
  simp only [mul_div_assoc, mul_assoc]

end
end PrimeHorn.Planimeter

#print axioms PrimeHorn.Planimeter.oriented_radial_edge
#print axioms PrimeHorn.Planimeter.complexEdge_conj
#print axioms PrimeHorn.Planimeter.oriented_reading_eq_cell_mass
#print axioms PrimeHorn.Planimeter.oriented_cell_jump_829
#print axioms PrimeHorn.Planimeter.oriented_edge_829
#print axioms PrimeHorn.Planimeter.fixture_jump_829
#print axioms PrimeHorn.Planimeter.fixture_edge_829
#print axioms PrimeHorn.Planimeter.oriented_edge_829_eq_fixture_of_mark_agreement
