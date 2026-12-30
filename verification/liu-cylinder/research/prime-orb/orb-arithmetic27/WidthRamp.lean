import RateAnalytic

/-! ## Extension slopes approaching the final site -/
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
open scoped Classical

variable {K L A : Type} [Field K] [NumberField K] [Field A] [IsAlgClosed A]
  {n q d : ℕ} {P : ScaleParams} {s : Scale q P}
  {H : ColdPrice A} {i : K →+* A} {V : View Plane L} {S T : Sensors (𝓞 K) L}
  {z : Fin n → L → 𝓞 K} {B : Band} {a b h τ : ℝ}

def tilt (j : ℕ) : ℝ := 1/100 + decay j / 8
lemma tilt_low (j : ℕ) : 1/100 ≤ tilt j := by unfold tilt; linarith only [decay_pos j]
lemma tilt_high (j : ℕ) : tilt j ≤ 1/4 := by unfold tilt; linarith only [decay_one j]
lemma tilt_fall (j : ℕ) : tilt (j+1) ≤ tilt j := by
  unfold tilt
  linarith only [decay_pos j,decay_next j]

def ramp (j : ℕ) (ha : 0 < a) (hb : 0 < b) : Tent :=
  Tent.straight ⟨tilt j,-a⟩ ⟨-tilt j,b⟩
    (by change 0 < tilt j; linarith only [tilt_low j])
    (by change -tilt j < 0; linarith only [tilt_low j])
    (neg_lt_zero.mpr ha) (by change -a < b; linarith)

lemma ramp_value (j : ℕ) (ha : 0 < a) (hb : 0 < b) (x : ℝ) :
    (ramp j ha hb).W x = min (tilt j*x-a) (-tilt j*x+b) := by
  simp [ramp,Tent.W,sub_eq_add_neg]

lemma ramp_window (j : ℕ) (ha : 0 < a) (hb : 0 < b) (hab : a ≤ b) :
    (ramp j ha hb).Window a (200*b) b := by
  have h1 := mul_le_mul_of_nonneg_right (tilt_high j) ha.le
  have h2 := mul_le_mul_of_nonneg_right (tilt_low j) hb.le
  refine ⟨ha,by linarith,?_,?_,?_,?_⟩
  · simp only [ramp,Tent.f_straight,Line.mk_apply]
    linarith
  · simp only [ramp,Tent.f_straight,Tent.g_straight,Line.mk_apply]
    linarith
  · simp only [ramp,Tent.g_straight,Line.mk_apply]
    linarith
  · intro x
    rw [ramp_value,min_lt_iff]
    rcases le_or_gt (tilt j*x) 0 with hx|hx
    · exact .inl (by linarith)
    · exact .inr (by linarith)

lemma ramp_upper (j : ℕ) (ha : 0 < a) (hb : 0 < b) (x : ℝ) :
    (ramp j ha hb).W x + a ≤ tilt j * x := by
  rw [ramp_value]
  linarith only [min_le_left (tilt j*x-a) (-tilt j*x+b)]

lemma foot {r : ℝ} (j : ℕ) (hr : 0 < r) (hb : 0 < b) {x y : ℝ}
    (hx : x ∈ Set.Icc (r*b) b) (hy : 0 < y) (hnear : |log y - log x| ≤ log 2) :
    tilt (j+1) * y ≤ (ramp j (show 0 < r * decay j * b / 32 by have := decay_pos j; positivity) hb).W y := by
  have hx0 := (mul_pos hr hb).trans_le hx.1
  have small : x ≤ 2*y := by
    rw [← log_le_log_iff hx0 (by positivity : 0 < 2*y),log_mul (by norm_num) hy.ne']
    linarith only [(abs_le.mp hnear).1]
  have big : y ≤ 2*x := by
    rw [← log_le_log_iff hy (by positivity : 0 < 2*x),log_mul (by norm_num) hx0.ne']
    linarith only [(abs_le.mp hnear).2]
  rw [ramp_value,le_min_iff]
  constructor
  · have loss := mul_le_mul_of_nonneg_right (decay_next j) hy.le
    have margin := mul_le_mul_of_nonneg_left (hx.1.trans small) (decay_pos j).le
    unfold tilt
    linarith only [loss,margin]
  · linarith only [big,hx.2,mul_le_mul_of_nonneg_right (tilt_high j) hy.le,
      mul_le_mul_of_nonneg_right (tilt_high (j+1)) hy.le]

lemma ramp_lower (d j : ℕ) (hb : 0 < b) {x y : ℝ}
    (hx : x ∈ Set.Icc (ratio d*b) b) (hy : 0 < y) (hnear : |log y - log x| ≤ log 2) :
    tilt (j+1) * y ≤ (ramp j (cut_pos d j hb) hb).W y :=
  foot j (ratio_pos d) hb hx hy hnear

#print axioms ramp_window
#print axioms foot
#print axioms ramp_lower
end OrbArithmetic.Width
