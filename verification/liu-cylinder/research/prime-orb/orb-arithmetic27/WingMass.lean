import WingCone
import OAI.NumberTheory.ExtendedRiemannHypothesis.Comparison.ApertureMass

/-! ## A sector and its reflection exhaust the horizontal mass

Adapted from Comparison/ApertureMass and Angular/Width, OpenAI math revision
0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.
The omitted set lies in the union of two thin strips. No boundary regularity is needed.
-/
noncomputable section
set_option linter.concreteInstances false
set_option maxRecDepth 5000
set_option maxHeartbeats 950000

open OAI.NumberTheory.Transcendence.Tensor (Plane)
open MeasureTheory
open scoped Classical RealInnerProductSpace
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Spread
open Reflection.Mirror (reflY)

def sector (a T : ℝ) : Set Plane :=
  {P | 0 < P 0 ∧ a * P 0 ≤ P 1 ∧ P 1 ≤ T * P 0}

def mass (a T : ℝ) := ∫ P in sector a T, P 0 ∂angular

variable {a T : ℝ}
lemma measurable_sector (a T : ℝ) : MeasurableSet (sector a T) := by
  unfold sector
  simp only [Set.ofPred_and]
  refine (measurableSet_lt ?_ ?_).inter
    ((measurableSet_le ?_ ?_).inter (measurableSet_le ?_ ?_)) <;> fun_prop

lemma horizontal : ∫ x : Plane, max (x 0) 0 ∂angular = 1 := by
  simpa only [axis_inner, norm_axis] using integral_posPart_inner_angular axis

lemma mass_nonneg : 0 ≤ mass a T := by
  apply setIntegral_nonneg (measurable_sector a T)
  exact fun _ h => h.1.le

lemma mul_mass_le (c : ℝ) {f : Plane → ℝ} (hf : Integrable f angular)
    (hn : ∀ P, 0 ≤ f P) (h : ∀ P ∈ sector a T, c * P 0 ≤ f P) :
    c * mass a T ≤ ∫ P, f P ∂angular := by
  have hc : Integrable (fun P : Plane => c * P 0) angular :=
    Continuous.integrable_angular (by fun_prop)
  rw [mass, ← integral_const_mul]
  exact (setIntegral_mono_on hc.integrableOn hf.integrableOn (measurable_sector a T) h).trans
    (setIntegral_le_integral hf (.of_forall hn))

lemma mass_le_one : mass a T ≤ 1 := by
  rw [← horizontal, ← one_mul (mass a T)]
  exact mul_mass_le _ (Continuous.integrable_angular (by fun_prop))
    (fun _ => le_max_right ..) (fun _ _ => by simp)

def piece (a T : ℝ) : Plane → ℝ := (sector a T).indicator (fun P => P 0)
lemma piece_nonneg (a T : ℝ) (P : Plane) : 0 ≤ piece a T P := by
  by_cases h : P ∈ sector a T
  · simpa [piece,h] using h.1.le
  · simp [piece,h]

lemma unit_strip (i : Fin 2) {x : ℝ} (hx : 0 ≤ x) :
    ∫ P : Plane, {Q : Plane | |Q i| ≤ x}.indicator (fun _ => (1:ℝ)) P ∂angular ≤ 4*x := by
  have h := angular_real_strip_le
    (v:=EuclideanSpace.single i (1:ℝ)) (by simp) hx
  rw [integral_indicator (measurableSet_le (by fun_prop) measurable_const),
    setIntegral_const,smul_eq_mul,mul_one]
  simpa [PiLp.inner_apply] using h

lemma mass_lower (ha : 0 ≤ a) (ht : 0 < T) :
    1 / 2 - (4*a + 4*T⁻¹) ≤ mass a T := by
  let z (i : Fin 2) (v : ℝ) := {P : Plane | |P i| ≤ v}.indicator (fun _ => (1:ℝ))
  have iz (i : Fin 2) (v : ℝ) : Integrable (z i v) angular :=
    (integrable_const _).indicator (measurableSet_le (by fun_prop) measurable_const)
  have nz (i : Fin 2) (v : ℝ) (P : Plane) : 0 ≤ z i v P := by
    simp only [z,Set.indicator]
    split <;> norm_num
  have hf : Integrable (piece a T) angular :=
    (show Integrable (fun P : Plane => P 0) angular from
      Continuous.integrable_angular (by fun_prop)).indicator (measurable_sector a T)
  let g := piece a T ∘ reflY
  have hg : Integrable g angular := (measurePreserving_angular reflY).integrable_comp_of_integrable hf
  have big : (∫ P : Plane, max (P 0) 0 ∂angular) ≤
      ∫ P, (piece a T P + g P) + (z 1 a P + z 0 T⁻¹ P) ∂angular := by
    refine integral_mono_ae (Continuous.integrable_angular (by fun_prop))
      ((hf.add hg).add ((iz _ _).add (iz _ _))) ?_
    filter_upwards [ae_norm_angular] with P hP
    have h (i : Fin 2) : |P i| ≤ 1 := by simpa [hP] using PiLp.norm_apply_le P i
    have h₁ := piece_nonneg a T P
    have h₂ : 0 ≤ g P := piece_nonneg a T _
    have h₃ := nz 1 a P
    have h₄ := nz 0 T⁻¹ P
    have h₅ := (le_abs_self (P 0)).trans (h 0)
    by_cases pos : 0 < P 0
    · rw [max_eq_left pos.le]
      by_cases small : |P 1| ≤ a
      · have e : z 1 a P = 1 := Set.indicator_of_mem small _
        linarith
      by_cases vert : |P 0| ≤ T⁻¹
      · have e : z 0 T⁻¹ P = 1 := Set.indicator_of_mem vert _
        linarith
      have hi : |P 1| ≤ T * P 0 := by
        rw [abs_of_pos pos, ← one_div] at vert
        exact (h 1).trans ((div_lt_iff₀' ht).mp (not_le.mp vert)).le
      have lo : a * P 0 ≤ |P 1| := (mul_le_of_le_one_right ha h₅).trans (not_le.mp small).le
      rcases le_total 0 (P 1) with hj | hj
      · rw [abs_of_nonneg hj] at lo hi
        have e : piece a T P = P 0 := Set.indicator_of_mem (show P ∈ sector a T from ⟨pos,lo,hi⟩) _
        linarith
      · rw [abs_of_nonpos hj] at lo hi
        have hit : reflY P ∈ sector a T := by simpa [sector] using And.intro pos (And.intro lo hi)
        have e : g P = P 0 := by simp [g,piece,hit]
        linarith
    · rw [max_eq_right (not_lt.mp pos)]
      exact add_nonneg (add_nonneg h₁ h₂) (add_nonneg h₃ h₄)
  have e : ∫ P, g P ∂angular = ∫ P, piece a T P ∂angular :=
    (measurePreserving_angular reflY).integral_comp reflY.toHomeomorph.measurableEmbedding _
  have ef : ∫ P, piece a T P ∂angular = mass a T := integral_indicator (measurable_sector a T)
  rw [horizontal,integral_add (show Integrable (fun P => piece a T P + g P) angular from hf.add hg)
      (show Integrable (fun P => z 1 a P + z 0 T⁻¹ P) angular from (iz _ _).add (iz _ _)),integral_add hf hg,
    integral_add (iz _ _) (iz _ _),e,ef] at big
  have hz₁ : ∫ P, z 1 a P ∂angular ≤ 4*a := unit_strip 1 ha
  have hz₂ : ∫ P, z 0 T⁻¹ P ∂angular ≤ 4*T⁻¹ := unit_strip 0 (inv_nonneg.mpr ht.le)
  linarith only [big,hz₁,hz₂,ha,inv_nonneg.mpr ht.le]


#print axioms unit_strip
#print axioms mass_lower
end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Spread
