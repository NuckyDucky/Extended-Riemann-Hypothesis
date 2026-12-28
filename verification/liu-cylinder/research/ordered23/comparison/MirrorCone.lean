import OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Secant.Spec
import OAI.NumberTheory.ExtendedRiemannHypothesis.Label.Reveal
import OAI.NumberTheory.Transcendence.Tensor.Flat.Geometry
/- Independent squeeze for OpenAI math Resonance/Secant/Cone.
Uses the half perimeter theorem in Tensor/Flat/Geometry and
the angular width identity in Price/Geometry/Width (Apache-2.0). -/
noncomputable section
namespace Mirror23
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance
open OAI.NumberTheory.Transcendence.Tensor
open Real MeasureTheory
open scoped Classical RealInnerProductSpace

def tip : Plane := !₂[-1, 1]
def base (t : ℝ) : Plane := !₂[t, 0]
def bill (t : ℝ) := ((Cell.seg (base t) ⊔ Cell.seg tip).width - (Cell.seg (base t)).width)

lemma tip_norm : ‖tip‖ = √2 := by
  rw [← Real.sqrt_sq (norm_nonneg _),plane_norm_sq]
  norm_num [tip]

theorem triangle (t : ℝ) : bill t = (√2 + √((t+1)^2+1) - |t|)/2 := by
  have a : ‖base t‖ = |t| := by
    rw [← Real.sqrt_sq (norm_nonneg _),plane_norm_sq]
    simp [base,Real.sqrt_sq_eq_abs]
  have b : dist (base t) tip = √((t+1)^2+1) := by
    rw [dist_eq_norm,← Real.sqrt_sq (norm_nonneg _),plane_norm_sq]
    simp [base,tip,sub_neg_eq_add]
  unfold bill
  rw [← Cell.hull_singleton tip,← Cell.hull_insert,Cell.width_hull,
    Flat.Cap.width_triangle,perim3,Cell.width_seg,dist_zero_left,dist_zero_right,b,a,tip_norm]
  ring

def ramp (t : ℝ) (P : Plane) := max (P 1 - P 0 - max (t * P 0) 0) 0

lemma ramp_int (t : ℝ) : (∫ P, ramp t P ∂angular) = bill t := by
  rw [bill,Cell.width_sup_seg_sub]
  congr 1
  funext P
  simp [Cell.support_seg,plane_inner,tip,base,ramp,sub_eq_neg_add]

lemma ramp_ok (t : ℝ) : Integrable (ramp t) angular :=
  Continuous.integrable_angular (by unfold ramp; fun_prop)

theorem bracket (t : ℝ) (ht : 0 ≤ t) :
    √2 - bill t ≤ coneIntegral ∧ coneIntegral ≤ bill (-t) := by
  let S := {P : Plane | 0 < P 0 ∧ P 0 < P 1}
  let f := fun P : Plane => P 1 - P 0
  have ms : MeasurableSet S := by
    rw [show S = {P : Plane | 0 < P 0 ∧ P 0 < P 1} from rfl, Set.ofPred_and]
    exact MeasurableSet.inter (measurableSet_lt measurable_const (by fun_prop))
      (measurableSet_lt (by fun_prop) (by fun_prop))
  have hf : Integrable (S.indicator f) angular :=
    (Continuous.integrable_angular (by unfold f; fun_prop : Continuous f)).indicator ms
  have z : bill 0 = √2 := by rw [triangle]; norm_num
  change _ ≤ (∫ P in S, f P ∂angular) ∧ (∫ P in S, f P ∂angular) ≤ _
  rw [← integral_indicator ms,← z,← ramp_int,← ramp_int,← ramp_int,
    ← integral_sub (ramp_ok 0) (ramp_ok t)]
  constructor
  · apply integral_mono ((ramp_ok 0).sub (ramp_ok t)) hf
    intro P
    by_cases h : P ∈ S
    · rw [Set.indicator_of_mem h]
      have u : P 0 < P 1 := h.2
      simp [ramp,f,max_def]; split_ifs <;> linarith
    rw [Set.indicator_of_notMem h]
    simp only [S,Set.mem_ofPred_eq,not_and] at h
    by_cases a : 0 < P 0
    · have b := h a
      simp [ramp,max_def]; split_ifs <;> linarith
    · simp [ramp,max_eq_right (mul_nonpos_of_nonneg_of_nonpos ht (le_of_not_gt a))]
  · apply integral_mono hf (ramp_ok _)
    intro P
    by_cases h : P ∈ S
    · rw [Set.indicator_of_mem h]
      have x : 0 < P 0 := h.1
      unfold ramp f
      rw [max_eq_right (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht) x.le),sub_zero]
      exact le_max_left ..
    rw [Set.indicator_of_notMem h]
    exact le_max_right ..

def c := (√2-1)/2

lemma squeeze (u : ℝ) (hu : 0 < u) (e : ℝ) (he : 0 < e) (h : 1 ≤ u*e) :
    √(u^2+1) ≤ u+e := by
  rw [Real.sqrt_le_iff]
  exact ⟨by positivity, by nlinarith [sq_nonneg e]⟩

theorem exact_cone : coneIntegral = c := by
  have lim (e : ℝ) (he : 0 < e) : c-e ≤ coneIntegral ∧ coneIntegral ≤ c+e := by
    let t := 1 + e⁻¹
    have u : 1 < t := by unfold t; simp [he]
    have h : (t-1)*e = 1 := by unfold t; rw [add_sub_cancel_left,inv_mul_cancel₀ he.ne']
    obtain ⟨a,b⟩ := bracket t (by linarith)
    rw [triangle,abs_of_pos (by linarith : 0 < t)] at a
    rw [triangle,abs_neg,abs_of_pos (by linarith : 0 < t),
      show (-t+1)^2 = (t-1)^2 by ring] at b
    have m := squeeze (t+1) (by linarith) e he (by nlinarith)
    have n := squeeze (t-1) (by linarith) e he h.ge
    unfold c
    constructor <;> linarith
  rcases lt_trichotomy coneIntegral c with h|h|h
  · linarith [(lim ((c-coneIntegral)/2) (by linarith)).1]
  · exact h
  · linarith [(lim ((coneIntegral-c)/2) (by linarith)).2]

theorem small_loss {W : ℝ} (hw : 1 < W) :
    c ≤ bill (-W) ∧ bill (-W) ≤ c + (W-1)⁻¹ / 2 := by
  have a := (bracket W (by linarith)).2
  rw [exact_cone] at a
  refine ⟨a,?_⟩
  have v : 0 < W-1 := by linarith
  have b := squeeze (W-1) v _ (inv_pos.mpr v) (mul_inv_cancel₀ v.ne').ge
  rw [triangle,abs_neg,abs_of_pos (by linarith : 0 < W),
    show (-W+1)^2 = (W-1)^2 by ring]
  unfold c
  linarith

#print axioms exact_cone
#print axioms small_loss
#print axioms triangle
#print axioms bracket
end Mirror23
