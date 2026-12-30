import WidthWedge

/-! ## Only the increment between successive tents is payable -/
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

omit [NumberField K] [IsAlgClosed A] in
lemma buy_tent [Finite L] [Nonempty L] [Mask.Law]
    (S : Sensors (𝓞 K) L) (V : View Plane L) (P : Pricing (𝓞 K) A)
    (z : Fin n → L → 𝓞 K) (t : Tent) {p u : ℝ} (hp : 0 ≤ p) (hu : 0 < u)
    (cheap : ∀ l, (∀ y, t.W y ≤ fee p u y) ∨
      ∃ t', S.Has (z l) t' ∧ ∀ y, t.W y ≤ max (t'.W y) 0 + fee p u y) :
    ∃ W : Sensors (𝓞 K) L, Preserves S W ∧ (∀ l, W.Has (z l) t) ∧
      W.bar V P ≤ S.bar V P + n*(p/u) := by
  let T : Sensors (𝓞 K) L := { I := Fin n, z := z, tent := fun _ => t }
  refine ⟨S ++ T,fun _ _ h => h.inl T,fun l => (T.has l).inr S,?_⟩
  apply le_of_tendsto_of_tendsto (tendsto_price ..) ((tendsto_price ..).add_const _)
  filter_upwards [barFilter_pos] with b hb
  refine le_trans (price_fee (S ++ T) S V P hb
    (Sum.elim (fun _ => 0) (fun _ => p)) (Sum.elim (fun _ => 1) (fun _ => u))
    (Sum.rec (fun _ => le_rfl) (fun _ => hp))
    (Sum.rec (fun _ => zero_lt_one) (fun _ => hu)) ?_) ?_
  · rintro (i|l)
    · refine .inr ⟨_,S.has i,fun y => ?_⟩
      simp only [Sum.elim_inl,fee_zero,add_zero]
      exact le_max_left ..
    · exact cheap l
  · rw [Sensors.sum_append]
    simp only [Sum.elim_inl,Sum.elim_inr,zero_div,Finset.sum_const_zero,zero_add]
    apply add_le_add le_rfl
    change ∑ _ : Fin n, p/u ≤ _
    simp

def node (j : ℕ) (he : 0 < e) (hc : 0 < c) (hx : 0 < x) :=
  wedge j he (div_pos hx (pow_pos hc 2)) (mul_pos hx hc)

lemma node_floor (j : ℕ) (he : 0 < e) (hc : 1 < c) (hx : 0 < x)
    (ht : y ∈ Set.Icc (x/c) x) {v : ℝ} (hv : 0 < v) (near : |log v-log y| ≤ log c) :
    tilt j*v ≤ (node j he (zero_lt_one.trans hc) hx).W v := by
  have hc' := zero_lt_one.trans hc
  have h₁ := log_le_log (div_pos hx hc') ht.1
  have h₂ := log_le_log ((div_pos hx hc').trans_le ht.1) ht.2
  rw [log_div hx.ne' hc'.ne'] at h₁
  apply wedge_floor
  constructor
  · rw [← log_le_log_iff (div_pos hx (pow_pos hc' 2)) hv,
      log_div hx.ne' (pow_pos hc' 2).ne',log_pow]
    norm_num
    linarith only [h₁,(abs_le.mp near).1]
  · rw [← log_le_log_iff hv (mul_pos hx hc'),log_mul hx.ne' hc'.ne']
    linarith only [h₂,(abs_le.mp near).2]

omit [NumberField K] [IsAlgClosed A] in
lemma node_next [Finite L] [Nonempty L] [Mask.Law]
    (V : View Plane L) (P : Pricing (𝓞 K) A) (he : 0 < e) (hc : 1 < c) (hx : 0 < x)
    (old : ∀ l, T.Has (z l) (node j he (zero_lt_one.trans hc) hx)) :
    ∃ W : Sensors (𝓞 K) L, Preserves T W ∧
      (∀ l, W.Has (z l) (node j he (zero_lt_one.trans hc) (mul_pos hx (zero_lt_one.trans hc)))) ∧
      W.bar V P ≤ T.bar V P + n*((tilt j+e)*c^2*(c-1)) := by
  have cp := zero_lt_one.trans hc
  have h₁ : x / c^2 ≤ x*c / c^2 :=
    div_le_div_of_nonneg_right (le_mul_of_one_le_right hx.le hc.le) (sq_nonneg _)
  have h₂ : x*c / c^2 ≤ x*c :=
    div_le_self (mul_pos hx cp).le (one_le_pow₀ hc.le)
  have h₃ : x*c ≤ x*c*c := le_mul_of_one_le_right (mul_pos hx cp).le hc.le
  have ep : 0 ≤ tilt j+e := by linarith only [tilt_low j,he]
  rw [show (tilt j+e)*c^2*(c-1) = (tilt j+e)*(x*c*c-x*c) / (x*c/c^2) by
    field_simp]
  exact buy_tent T V P z _ (mul_nonneg ep (sub_nonneg.mpr h₃))
    (div_pos (mul_pos hx cp) (pow_pos cp 2))
    (fun l => .inr ⟨_,old l,wedge_move j he (div_pos hx (pow_pos cp 2)) (mul_pos hx cp) h₁ h₂ h₃⟩)

#print axioms buy_tent
#print axioms node_floor
#print axioms node_next
end OrbArithmetic.Width
