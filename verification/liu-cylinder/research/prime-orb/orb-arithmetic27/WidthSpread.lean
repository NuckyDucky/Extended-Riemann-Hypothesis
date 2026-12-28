import WidthNode

/-! ## A finite series of overlapping tents on a logarithmic mesh -/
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


omit [NumberField K] [IsAlgClosed A] in
lemma spread [Finite L] [Nonempty L] [Mask.Law]
    (S : Sensors (𝓞 K) L) (V : View Plane L) (P : Pricing (𝓞 K) A)
    (z : Fin n → L → 𝓞 K) (j : ℕ) (he : 0 < e) (hc : 1 < c) (ha : 0 < a) (m : ℕ) :
    ∃ W : Sensors (𝓞 K) L, Preserves S W ∧
      (∀ l, W.Has (z l) (node j he (zero_lt_one.trans hc)
        (mul_pos ha (pow_pos (zero_lt_one.trans hc) m)))) ∧
      (∀ x ∈ Set.Icc a (a*c^m), ∀ l, ∃ t, W.Has (z l) t ∧
        ∀ y : ℝ, 0 < y → |log y-log x| ≤ log c → tilt j*y ≤ t.W y) ∧
      W.bar V P ≤ S.bar V P + n*((tilt j+e)*(2*c^3 + c^2*(m*(c-1)))) := by
  have cp := zero_lt_one.trans hc
  induction m with
  | zero =>
    have ep : 0 ≤ tilt j+e := by linarith only [tilt_low j,he]
    obtain ⟨W,keep,offer,bill⟩ := buy_tent S V P z (node j he cp ha)
      (mul_nonneg ep (mul_pos ha cp).le) (half_pos (div_pos ha (pow_pos cp 2)))
      (fun _ => .inl (wedge_first j he _ _))
    simp only [pow_zero,mul_one,Nat.cast_zero,zero_mul,mul_zero,add_zero]
    refine ⟨W,keep,offer,?_,?_⟩
    · intro x h l
      exact ⟨_,offer l,fun y => node_floor (v:=y) j he hc ha ⟨(div_le_self ha.le hc.le).trans h.1,h.2⟩⟩
    · exact bill.trans_eq (by field_simp)
  | succ m ih =>
    obtain ⟨T,keep,last,covers,hp⟩ := ih
    obtain ⟨W,ext,offer,bill⟩ := node_next V P he hc (mul_pos ha (pow_pos cp m)) last
    simp only [pow_succ,← mul_assoc a,Nat.cast_succ]
    refine ⟨W,fun _ _ h => ext (keep h),offer,?_,?_⟩
    · intro x hx l
      rcases le_total x (a*c^m) with h|h
      · obtain ⟨t,ht,ok⟩ := covers x ⟨hx.1,h⟩ l
        exact ⟨_,ext ht,ok⟩
      · have low : a*c^m*c / c ≤ x := by rwa [mul_div_cancel_right₀ _ cp.ne']
        exact ⟨_,offer l,fun y => node_floor (v:=y) j he hc _ ⟨low,hx.2⟩⟩
    · linarith only [bill,hp]

#print axioms spread
end OrbArithmetic.Width
