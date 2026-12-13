import AxisReflectionLift
import OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Fan.Compose

/-!
# Supplying every fan from field-independent Boolean gates

The search and wall geometry come from OpenAI math,
Reflection/Fan/Compose and Wall, revision
0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.
-/

namespace FieldTarget.AxisReflection
open OAI.NumberTheory.ExtendedRiemannHypothesis
open Fan (wall wall_width wall_defect splitting_of_binary)

theorem splitting : Fan.SplittingThm := by
  intro K _ _
  obtain ⟨C,h⟩ := binary K
  refine ⟨max 10000 C,?_⟩
  intro Q hQ
  obtain ⟨hq,hc⟩ := max_le_iff.mp hQ
  have h1 : 1 ≤ Q := by linarith only [hq]
  have h0 := zero_lt_one.trans_le h1
  apply splitting_of_binary hq
  intro v hv
  apply h Q hc
  constructor
  · intro U
    exact (wall_width h1 (neg_ne_zero.mpr hv) U).trans
      (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))
  · intro U
    exact (wall_defect h0 hv U).trans
      (div_le_div_of_nonneg_right (by norm_num) (by positivity))

end FieldTarget.AxisReflection

#print axioms FieldTarget.AxisReflection.splitting
