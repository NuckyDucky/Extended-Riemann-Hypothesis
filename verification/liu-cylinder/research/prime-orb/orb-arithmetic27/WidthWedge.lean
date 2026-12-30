import WidthPatch

/-! ## Overlapping tents of independently chosen rise and fall -/
/-! ## A receiver with a price for the width left uncovered -/
noncomputable section
namespace OrbArithmetic.Width
open Filter Real Topology NumberField FieldTarget
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.ExtendedRiemannHypothesis
open Primes Activation Activation.High
set_option linter.concreteInstances false
set_option maxRecDepth 5000
set_option maxHeartbeats 950000
open OrbArithmetic.Windows

variable {K L A : Type} [Field K] [NumberField K] [Field A] [IsAlgClosed A]
  {n q d : ℕ} {P : ScaleParams} {s : Scale q P}
  {H : ColdPrice A} {i : K →+* A} {V : View Plane L} {S T : Sensors (𝓞 K) L}
  {z : Fin n → L → 𝓞 K} {B : Band} {a b h τ : ℝ}
variable {j : ℕ} {e c x y a' b' : ℝ}

open private price_fee price_mono tendsto_price fee fee_zero from
  OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Sensor.ProductFormula

def wedge (j : ℕ) (he : 0 < e) (ha : 0 < a) (hb : 0 < b) : Tent :=
  Tent.straight ⟨1,-((1-tilt j)*a)⟩ ⟨-e,(tilt j+e)*b⟩
    one_pos (neg_lt_zero.mpr he)
    (neg_lt_zero.mpr (mul_pos (by linarith only [tilt_high j]) ha))
    (by
      change -((1-tilt j)*a) < (tilt j+e)*b
      exact (neg_lt_zero.mpr (mul_pos (by linarith only [tilt_high j]) ha)).trans
        (mul_pos (by linarith only [tilt_low j,he]) hb))

lemma wedge_value (j : ℕ) (he : 0 < e) (ha : 0 < a) (hb : 0 < b) (x : ℝ) :
    (wedge j he ha hb).W x = min (x-(1-tilt j)*a) (-e*x+(tilt j+e)*b) := by
  simp [wedge,Tent.W,sub_eq_add_neg]

lemma wedge_floor (j : ℕ) (he : 0 < e) (ha : 0 < a) (hb : 0 < b)
    (hx : x ∈ Set.Icc a b) : tilt j*x ≤ (wedge j he ha hb).W x := by
  rw [wedge_value,le_min_iff]
  constructor
  · linarith only [mul_le_mul_of_nonneg_left hx.1 (by linarith only [tilt_high j] : 0 ≤ 1-tilt j)]
  · linarith only [mul_le_mul_of_nonneg_left hx.2 (by linarith only [tilt_low j,he] : 0 ≤ tilt j+e)]

lemma wedge_first (j : ℕ) (he : 0 < e) (ha : 0 < a) (hb : 0 < b) (x : ℝ) :
    (wedge j he ha hb).W x ≤ fee ((tilt j+e)*b) (a/2) x := by
  rw [wedge_value,fee,min_le_iff]
  split_ifs with h
  · right
    have hx : 0 ≤ x := by linarith
    linarith only [mul_nonneg he.le hx]
  · left
    linarith only [h,ha,mul_le_mul_of_nonneg_right (tilt_high j) ha.le]

lemma wedge_move (j : ℕ) (he : 0 < e) (ha : 0 < a) (hb : 0 < b)
    (ha' : a ≤ a') (hab : a' ≤ b) (hb' : b ≤ b') (x : ℝ) :
    (wedge j he (ha.trans_le ha') (hb.trans_le hb')).W x ≤
      max ((wedge j he ha hb).W x) 0 + fee ((tilt j+e)*(b'-b)) a' x := by
  rw [wedge_value,wedge_value,fee]
  have f := mul_le_mul_of_nonneg_left ha' (by linarith only [tilt_high j] : 0 ≤ 1-tilt j)
  have g : 0 ≤ tilt j+e := by linarith only [tilt_low j,he]
  split_ifs with h
  · apply (sub_le_iff_le_add).mp
    refine le_trans (le_min ?_ ?_) (le_max_left ..)
    · linarith only [min_le_left (x-(1-tilt j)*a') (-e*x+(tilt j+e)*b'),
        mul_le_mul_of_nonneg_left hb' g,f]
    · linarith only [min_le_right (x-(1-tilt j)*a') (-e*x+(tilt j+e)*b')]
  · rw [add_zero]
    refine (min_le_left ..).trans ((le_min ?_ ?_).trans (le_max_left ..))
    · linarith only [f]
    · have h' := le_of_not_gt h
      linarith only [mul_le_mul_of_nonneg_left (h'.trans hab) g,
        mul_le_mul_of_nonneg_left h' (by linarith only [tilt_high j] : 0 ≤ 1-tilt j)]

#print axioms wedge_floor
#print axioms wedge_first
#print axioms wedge_move
end OrbArithmetic.Width
