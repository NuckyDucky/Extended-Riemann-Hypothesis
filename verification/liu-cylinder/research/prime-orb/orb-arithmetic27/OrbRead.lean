import OrbWire
import OrbRatio
import OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Sensor.Read
import OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Sensor.Law
import OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.MaskPrice.Basic
import OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.MaskPrice.Join
import OAI.NumberTheory.ExtendedRiemannHypothesis.Comparison.Gain

/-! ## A single broad sensor already in the system pays for a chosen answer. -/
namespace OrbArithmetic
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.ExtendedRiemannHypothesis.Activation
open OAI.NumberTheory.Transcendence.Tensor
open Filter MeasureTheory
open scoped Classical Topology
noncomputable section
set_option linter.concreteInstances false
attribute [local implicit_reducible] Bose.addRows Bose.addTaps Bose.addTap Bose.setLabel Bose.mask

def backSite : Plane := (-1 / 100 : ℝ) • axis
lemma gap_site : ‖finalSite - backSite‖ = (1:ℝ)/50 := by
  rw [finalSite,backSite,← sub_smul,norm_smul,norm_axis,Real.norm_eq_abs]
  norm_num

variable {a b t : ℝ}
def broad (ha : 0 < a) (hb : 0 < b) : Tent :=
  Tent.straight ⟨1/100,-a⟩ ⟨-1/100,b⟩ (by norm_num) (by norm_num)
    (neg_lt_zero.mpr ha) (by change -a < b; linarith)

@[simp] lemma broad_value (ha : 0 < a) (hb : 0 < b) (x : ℝ) :
    (broad ha hb).W x = min (1/100*x-a) (-1/100*x+b) := by
  simp [broad,Tent.W,sub_eq_add_neg]

lemma dummy_broad (ha : 0 < a) (hb : 0 < b) (ht : 0 < t) :
    (broad ha hb).mask.dummy t = wire finalSite backSite a b t := by
  let u : Line := ⟨1/100,-a⟩
  let v : Line := ⟨-1/100,b⟩
  have he (x : Plane) : (broad ha hb).mask.dummyProfile x = ((u.pair-v.pair) x)⁺ := by
    rw [Mask.dummyProfile,Fintype.sum_unique,PL.add_apply,PL.sub_apply,PL.sub_apply,
      Tent.mask_headProfile,Tent.mask_profile,Tent.mask_sideProfile,Pair.pl_apply,Pair.sub_apply]
    change (broad ha hb).f _ - (broad ha hb).W _ + ((broad ha hb).g _ - v.pair x) = _
    simp only [Tent.W,broad,Tent.f_straight,Tent.g_straight,Line.pair_apply,u,v,
      sub_self,add_zero,posPart_def]
    rcases le_total (Line.mk (1/100) (-a) (x 0)) (Line.mk (-1/100) b (x 0)) with h|h
    · rw [min_eq_left h,sub_self,max_eq_right (sub_nonpos.mpr h)]
    · rw [min_eq_right h,max_eq_left (sub_nonneg.mpr h)]
  unfold Mask.dummy
  simp_rw [he]
  exact integral_pair_bose ht (show (u.pair-v.pair).b < 0 by change -a-b < 0; linarith)

variable {F L X R : Type} [Field F] [CommRing R] [Finite X] [Finite L]

omit [Finite X] [Finite L] in
lemma joint_embeds (T : Bose R L X) (z : L → R) (ha : 0 < a) (hb : 0 < b) :
    (joint T ⟨backSite,b⟩ ⟨finalSite,-a⟩ (Signal.C z - Signal.var ())).Embeds
      (T.mask (broad ha hb).mask (Signal.C z)) id := by
  refine Bose.embeds_id le_rfl rfl ?_
  rintro (i|⟨⟩)
  · exact Bose.Taps.tap (T := T.mask (broad ha hb).mask (Signal.C z)) (.inl i)
  · have h := Bose.Taps.tap (T := T.mask (broad ha hb).mask (Signal.C z)) (.inr (.inl ()))
    change (T.mask _ _).Taps (Signal.rename Sum.inl (Signal.C z) -
      ∑ y : Unit, Signal.var (Sum.inr y)) (⟨finalSite,-a⟩ : Pair) at h
    change (T.mask _ _).Taps (Signal.rename Sum.inr (Signal.C z - Signal.var ())) _
    simp only [map_sub,Signal.rename_C,Signal.rename_var,Fintype.sum_unique] at h ⊢
    exact h

variable [Mask.Law]

lemma joint_bound (T : Bose R L X) (P : Pricing R F) (z : L → R)
    (ha : 0 < a) (hb : 0 < b) (ht : 0 < t)
    (hr : T.Read (Signal.C z) (broad ha hb).mask.profile) :
    (joint T ⟨backSite,b⟩ ⟨finalSite,-a⟩ (Signal.C z - Signal.var ())).press P t ≤
      T.press P t + (wire finalSite backSite a b t : ℝ) := by
  let M := (broad ha hb).mask
  have hg : M.profile 0 < (M.profile ⊔ (0:Pair).pl) 0 := by
    exact lt_of_lt_of_le (broad ha hb).mask_neg (by simp)
  change T.Read _ M.profile at hr
  have h := Mask.Law.upper T P ht 1 M (hr.sup (.tap (Bose.Taps.center z))) hg
  have hz (x : Plane) : (M.profile x - (M.profile ⊔ (0:Pair).pl) x)⁺ = 0 :=
    posPart_eq_zero.mpr (sub_nonpos.mpr (le_max_left _ _))
  simp only [map_one,hz,integral_zero,EReal.coe_zero,add_zero] at h
  rw [← dummy_broad ha hb ht]
  exact ((Bose.Law.at_scale P ht).press_mono_one (joint_embeds T z ha hb)).trans h

variable [Sensors.Law]

omit [Sensors.Law] [Mask.Law] in
lemma bar_error {f g : ℝ → ℝ} {a b c d : ℝ}
    (hf : Tendsto f barFilter (𝓝 a)) (hg : Tendsto g barFilter (𝓝 b))
    (h : ∀ t : ℝ, 0 < t → f t ≤ g t + d + c/t) : a ≤ b + d := by
  have h0 : Tendsto (fun t => c/t) barFilter (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_id.mono_left barFilter_le)
  simpa using le_of_tendsto_of_tendsto hf ((hg.add_const d).add h0) (barFilter_pos.mono h)

theorem copy_one [Nonempty L] (T : Sensors R L) (P : Pricing R F) (hp : ∀ x, P.v x ≤ 1)
    (V : View Plane L) (z : L → R) (ha : 0 < a) (hb : 0 < b)
    (hr : T.Has z (broad ha hb)) (S : Finset F) (hz : ∀ l, P.map (z l) ∈ S)
    (f : F → ℕ) {c : ℝ} (hc : 0 ≤ c) (hsize : S.card * a ≤ c * b) :
    T.bar (V ⊔ View.copy finalSite (f ∘ P.map ∘ z)) P ≤ T.bar V P + 1/50*c := by
  refine bar_error (c := S.card*a) (Sensors.Law.tendsto ..) (Sensors.Law.tendsto ..) ?_
  intro t ht
  let W := V ⊔ View.copy finalSite (f ∘ P.map ∘ z)
  have h := (wire_copy (T.bose V) P hp ht backSite finalSite ha hb z S hz f).trans
    (add_le_add_left (joint_bound (T.bose V) P z ha hb ht (hr.read V)) _)
  change (T.bose W).press P t + (wire finalSite backSite (S.card*a) b t : ℝ) ≤
    (T.bose V).press P t + (wire finalSite backSite a b t : ℝ) + (S.card*a/t : ℝ) at h
  rw [P.press_maskBose ht W T.neg T.z,P.press_maskBose ht V T.neg T.z,
    ← EReal.coe_add,← EReal.coe_add,← EReal.coe_add,EReal.coe_le_coe_iff] at h
  have hg := wire_gap ha (show 0 ≤ (S.card:ℝ)*a by positivity) hb ht
    (show 0 < (1:ℝ)/50 by norm_num) hc hsize
  simp only [wire,gap_site] at h
  unfold Sensors.price
  change P.maskPrice t W _ _ ≤ _
  linarith only [h,hg]

#print axioms copy_one
end
end OrbArithmetic
