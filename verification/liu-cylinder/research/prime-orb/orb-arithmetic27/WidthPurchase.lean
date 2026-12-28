import WidthSum

/-! ## A direct price for a band with no prime hypothesis -/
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

open private price_fee price_mono tendsto_price fee fee_zero from
  OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Sensor.ProductFormula

lemma cover (j : ℕ) (ha : 0 < a) (hb : 0 < b) {u : ℝ} (hu : a ≤ u) (x : ℝ) :
    (ramp j ha hb).W x ≤ max ((ramp j (ha.trans_le hu) hb).W x) 0 +
      fee (u-a) (a / tilt j) x := by
  rw [ramp_value, ramp_value, fee]
  split_ifs with hx
  · apply (sub_le_iff_le_add).mp
    refine le_trans (le_min ?_ ?_) (le_max_left ..)
    · linarith only [min_le_left (tilt j*x-a) (-tilt j*x+b)]
    · linarith only [min_le_right (tilt j*x-a) (-tilt j*x+b),hu]
  · rw [add_zero]
    have ht : 0 < tilt j := by linarith only [tilt_low j]
    have h : x*tilt j ≤ a := (le_div_iff₀ ht).mp (le_of_not_gt hx)
    exact le_trans (min_le_left ..) ((sub_nonpos.mpr (by rwa [mul_comm])).trans (le_max_right ..))

variable [Finite L] [Nonempty L] [Mask.Law] [NeZero n]

omit [NumberField K] [IsAlgClosed A] in
theorem purchase (S : Sensors (𝓞 K) L) (V : View Plane L) (P : Pricing (𝓞 K) A)
    (z : Fin n → L → 𝓞 K) (j : ℕ) (ha : 0 < a) (hb : 0 < b) (hab : a ≤ b) :
    (S ++ panel z j ha hb).bar V P ≤ S.bar V P + tilt j * n * (log b-log a) := by
  have ht : 0 < tilt j := by linarith only [tilt_low j]
  have hn : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  refine subdivide ha hab (mul_pos ht hn)
    (fun _ hx => (S ++ panel z j hx hb).bar V P) ?_ ?_
  · intro x hx he
    apply le_of_tendsto_of_tendsto (tendsto_price ..) (tendsto_price ..)
    filter_upwards [barFilter_pos] with t h
    apply price_mono V P h
    rintro (i|l)
    · exact .inr ⟨_,S.has i,fun _ => le_max_left ..⟩
    · refine .inl (fun u => ?_)
      change (ramp j hx hb).W u ≤ 0
      rw [ramp_value,min_le_iff]
      rcases le_or_gt (tilt j*u) x with hu|hu
      · exact .inl (by linarith)
      · exact .inr (by linarith)
  · intro x hx c hc
    have hxu := le_mul_of_one_le_right hx.le hc
    let U := panel z j hx hb
    let W := panel z j (hx.trans_le hxu) hb
    apply le_of_tendsto_of_tendsto (tendsto_price ..) ((tendsto_price ..).add_const _)
    filter_upwards [barFilter_pos] with t h
    refine le_trans (price_fee (S ++ U) (S ++ W) V P h
      (Sum.elim (fun _ => 0) (fun _ => x*c-x)) (Sum.elim (fun _ => 1) (fun _ => x/tilt j))
      (Sum.rec (fun _ => le_rfl) (fun _ => sub_nonneg.mpr hxu))
      (Sum.rec (fun _ => zero_lt_one) (fun _ => div_pos hx ht)) ?_) ?_
    · rintro (i|l)
      · refine .inr ⟨_,(S.has i).inl W,fun u => ?_⟩
        simp only [Sum.elim_inl,fee_zero,add_zero]
        exact le_max_left ..
      · exact .inr ⟨_,(W.has l).inr S,cover j hx hb hxu⟩
    · rw [Sensors.sum_append]
      simp only [Sum.elim_inl,Sum.elim_inr,zero_div,Finset.sum_const_zero,zero_add]
      apply add_le_add le_rfl
      change ∑ _ : Fin n, (x*c-x)/(x/tilt j) ≤ _
      rw [Finset.sum_const, Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
      apply le_of_eq
      field_simp

#print axioms cover
#print axioms purchase
end OrbArithmetic.Width
