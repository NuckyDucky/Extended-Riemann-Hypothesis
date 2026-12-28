import RateCells
import ArcSupply

/-! ## Each selected closed cell has one installed sensor with a positive buffer -/
noncomputable section
namespace OrbArithmetic.Points
open Filter Real NumberField FieldTarget
open OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis
open Primes Activation Activation.High Activation.Extraction Activation.LowSensors
open OrbArithmetic.Windows
open scoped Topology Classical
set_option linter.concreteInstances false
set_option maxRecDepth 6000
set_option maxHeartbeats 950000
open MeasureTheory

open private shape_high from OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.High.Tents
open private hi hi_pos m_ge small from
  OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.High.Seed

variable {K L : Type} [Field K] [NumberField K] {n q : ℕ} {P : ScaleParams}
  {s : Scale q P} {B : Band} {r : Radius} {Z : Finset ℝ}

def CoversCells (r : Radius) (Z : Finset ℝ) (B : Band) : Prop :=
  ∀ x ∈ B.carrier, ∃ v ∈ Z, |log x-v| ≤ r.inner/2

lemma in_cell {x : ℝ} (hx : x ∈ B.carrier) {v : ℝ} (hv : |log x-v| ≤ r.inner/2) :
    x ∈ (Batch.mk .first v).halfCore r := Batch.mem_halfCore.mpr ⟨B.pos_of_mem hx,hv⟩

omit [NumberField K] in
lemma CoversCells.backs (cover : CoversCells r Z B) (S : Sensors (𝓞 K) L)
    (z : Fin n → L → 𝓞 K) : Backs (install (shape r) z S [blockOf Z]) z B 0 := by
  refine ⟨r.inner/2,half_pos r.inner_pos,?_⟩
  intro x hx l
  obtain ⟨v,hv,hclose⟩ := cover x hx
  have hb : (Batch.mk .first v) ∈ [blockOf Z].flatten := by
    rw [List.flatten_singleton]
    exact List.mem_map_of_mem (Finset.mem_toList.mpr hv)
  refine ⟨_,install_has _ z S l hb,?_⟩
  intro y hy near
  apply le_trans _ (shape_high (Batch.core_of_near_halfCore (in_cell hx hclose) hy near))
  exact mul_le_mul_of_nonneg_right (by norm_num [Windows.slope,Windows.decay,Stage.depth]) hy.le

lemma CoversCells.below (cover : CoversCells r Z B)
    (bound : ∀ v ∈ Z, exp v ≤ s.b / s.X) :
    ∀ x ∈ B.carrier, x < 1/s.b := by
  intro x hx
  obtain ⟨v,hv,hclose⟩ := cover x hx
  let b := Batch.mk .first v
  have e : x ∈ b.window r := Batch.halfCore_subset_window (in_cell hx hclose)
  exact lt_of_le_of_lt ((e.2.trans (b.right_le r)).trans (mul_le_mul (bound v hv)
    (m_ge s) (by norm_num) (hi_pos s).le)) (small s)

#print axioms CoversCells.backs
#print axioms CoversCells.below
end OrbArithmetic.Points
