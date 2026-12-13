import TraceSubfields
import AbelianRows
import AbelianPath

namespace CylinderBand.Twelve
open PrimeHorn FieldTarget FieldTarget.MinimalCompositum FieldTarget.PrimePairs
open FieldTarget.PrimePairs.ClassReadout Filter SuperZetaResearch.Discriminant23SplitMass
open scoped Classical
noncomputable section
local instance (priority := 5000) (n : ℕ) : DecidableEq (Fin n) := instDecidableEqFin n

abbrev TraceLower (j : Fin 4) :=
  ↥(quadraticInLower ⊔ tracePart cyclotomicInLowerEquiv (mod12Character j))

abbrev TraceUpper (j : Fin 4) :=
  ↥(sexticInUpper ⊔ tracePart cyclotomicInUpperEquiv (mod12Character j))

instance traceLowerGalois (j : Fin 4) : IsGalois ℚ (TraceLower j) :=
  { to_isSeparable := inferInstance, to_normal := inferInstance }

instance traceUpperGalois (j : Fin 4) : IsGalois ℚ (TraceUpper j) :=
  { to_isSeparable := inferInstance, to_normal := inferInstance }

def traceDegree (j : Fin 4) : ℝ := Module.finrank ℚ ↥(traceFixed (mod12Character j))

theorem traceDegree_pos (j : Fin 4) : 0 < traceDegree j :=
  Nat.cast_pos.mpr Module.finrank_pos

theorem tracePart_mark {E : Type} [Field E] [NumberField E] [IsGalois ℚ E]
    {F G : IntermediateField ℚ E} [IsGalois ℚ ↥F] (e : ↥G ≃ₐ[ℚ] ↥cyclotomic)
    (j : Fin 4) (hd : F.LinearDisjoint ↥G) :
    ∀ᶠ p : ℕ in atTop, p.Prime →
      degreeMark ↥(F ⊔ tracePart e (mod12Character j)) p =
        if mod12Character j (p : ZMod 12) = 1 then traceDegree j * degreeMark ↥F p else 0 := by
  filter_upwards [tracePart_split F e (mod12Character j)] with p hs hp
  unfold degreeMark traceDegree
  rw [tracePart_rank e _ hd]
  by_cases h : mod12Character j (p : ZMod 12) = 1 <;>
    simp [hs hp, h, mul_comm]

theorem trace_base_mark (P : PlaceChoices) :
    ∀ᶠ p : ℕ in atTop, p.Prime →
      weight ↥quadraticInLower ↥sexticInUpper p =
        2 * (signedPrimeCoefficient P p * Real.log p) := by
  let : Algebra.IsQuadraticExtension ℚ Quadratic := ⟨discriminant23QuadraticSubfield_finrank⟩
  let eqQ := quadraticInLowerEquiv.trans quadraticEquiv.symm
  let eqS := sexticInUpperEquiv.trans sexticEquiv.symm
  filter_upwards [large_unramified Quadratic, large_unramified Sextic,
    large_unramified ↥quadraticInLower, large_unramified ↥sexticInUpper] with p hq hs hq' hs' hp
  rw [signedPrimeCoefficient_mul_log, ← relativeGoodPrimeScore_eq_twice_classLogWeight,
    relativeGoodPrimeScore, ite_eq_left ⟨hp,hq hp,hs hp⟩,
    relativeDedekindPrimeScore_of_splitTower Quadratic Sextic hp (hq hp) (hs hp)]
  unfold weight degreeMark
  rw [eqQ.toLinearEquiv.finrank_eq, eqS.toLinearEquiv.finrank_eq]
  have heq := split_iff_of_equiv _ _ eqQ hp (hq' hp)
  have hes := split_iff_of_equiv _ _ eqS hp (hs' hp)
  by_cases h : rationalPrimeSplitsCompletely Quadratic p
  · simp [heq, hes, h]
  · have hn := mt (rationalPrimeSplitsCompletely_of_tower Quadratic Sextic hp (hq hp) (hs hp)) h
    simp [heq, hes, h, hn]

theorem trace_raw_identity (P : PlaceChoices) (j : Fin 4) :
    ∀ᶠ p : ℕ in atTop, p.Prime → unit12 p →
      signAxis j * rawChannelMark P (j,2) p =
        (traceDegree j)⁻¹ * weight (TraceLower j) (TraceUpper j) p -
          (1/2)*weight ↥quadraticInLower ↥sexticInUpper p := by
  filter_upwards [tracePart_mark cyclotomicInLowerEquiv j lower_linearDisjoint,
    tracePart_mark cyclotomicInUpperEquiv j upper_linearDisjoint, trace_base_mark P]
    with p hl hu hb hp h12
  have hval : A (col (paintAt P p).2) 2 = signedPrimeCoefficient P p := by
    rcases possible P p with h|h|h <;> norm_num [paintAt, kindAt, h, col, A]
  have hm : signAxis j * rawChannelMark P (j,2) p =
      (signAxis j * Q (res (p%12)) j) * (signedPrimeCoefficient P p * Real.log p) := by
    rw [← hval]
    simp only [rawChannelMark, M, Matrix.kroneckerMap_apply, ix, paintAt]
    ring
  have hsg : signAxis j * Q (res (p%12)) j = 1 ∨ signAxis j * Q (res (p%12)) j = -1 := by
    rcases h12 with h|h|h|h <;> fin_cases j <;> norm_num [signAxis, h, res, Q]
  have hr := mod12Character_row j h12
  have hw : weight (TraceLower j) (TraceUpper j) p =
      if mod12Character j (p : ZMod 12) = 1 then traceDegree j *
        weight ↥quadraticInLower ↥sexticInUpper p else 0 := by
    unfold weight
    rw [hl hp, hu hp]
    split <;> ring
  rw [hm, hw, hb hp, ← hr]
  have hd := (traceDegree_pos j).ne'
  rcases hsg with h|h <;> rw [h] <;> norm_num <;> field_simp
  ring

end
end CylinderBand.Twelve
#print axioms CylinderBand.Twelve.traceDegree_pos
#print axioms CylinderBand.Twelve.tracePart_mark
#print axioms CylinderBand.Twelve.trace_base_mark
#print axioms CylinderBand.Twelve.trace_raw_identity
