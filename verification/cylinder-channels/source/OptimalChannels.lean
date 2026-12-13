import StepFiveChannels

namespace CylinderBand.Twelve
open FieldTarget.PrimePairs.ClassReadout PrimeHorn Real MeasureTheory Set Filter Finset CylinderBand.Order CylinderBand.Sieve
open scoped Classical
noncomputable section

private def BoundedOn (J : Set ℝ) (f : ℝ → ℝ) :=
  Measurable f ∧ ∃ C, 0 ≤ C ∧ ∀ x ∈ J, |f x| ≤ C

private theorem BoundedOn.const (J : Set ℝ) (c : ℝ) :
    BoundedOn J (fun _ => c) :=
  ⟨measurable_const, |c|, abs_nonneg _, fun _ _ => le_rfl⟩

private theorem BoundedOn.iteConst {J E : Set ℝ} (hE : MeasurableSet E) (c : ℝ) :
    BoundedOn J (fun x => if x ∈ E then c else 0) := by
  refine ⟨Measurable.ite hE measurable_const measurable_const, |c|, abs_nonneg _, ?_⟩
  intro x _
  change |(if x ∈ E then c else 0)| ≤ |c|
  split <;> simp [abs_nonneg]

private theorem BoundedOn.add {J : Set ℝ} {f g : ℝ → ℝ}
    (hf : BoundedOn J f) (hg : BoundedOn J g) : BoundedOn J (fun x => f x + g x) := by
  obtain ⟨hm, C, hC, hb⟩ := hf
  obtain ⟨hn, D, hD, hc⟩ := hg
  exact ⟨hm.add hn, C + D, add_nonneg hC hD, fun x hx =>
    (abs_add_le _ _).trans (add_le_add (hb x hx) (hc x hx))⟩

private theorem BoundedOn.sub {J : Set ℝ} {f g : ℝ → ℝ}
    (hf : BoundedOn J f) (hg : BoundedOn J g) : BoundedOn J (fun x => f x - g x) := by
  obtain ⟨hm, C, hC, hb⟩ := hf
  obtain ⟨hn, D, hD, hc⟩ := hg
  exact ⟨hm.sub hn, C + D, add_nonneg hC hD, fun x hx =>
    (abs_sub _ _).trans (add_le_add (hb x hx) (hc x hx))⟩

private theorem BoundedOn.mul {J : Set ℝ} {f g : ℝ → ℝ}
    (hf : BoundedOn J f) (hg : BoundedOn J g) : BoundedOn J (fun x => f x * g x) := by
  obtain ⟨hm, C, hC, hb⟩ := hf
  obtain ⟨hn, D, hD, hc⟩ := hg
  refine ⟨hm.mul hn, C * D, mul_nonneg hC hD, fun x hx => ?_⟩
  rw [abs_mul]
  exact mul_le_mul (hb x hx) (hc x hx) (abs_nonneg _) hC

private theorem BoundedOn.sum {ι : Type} {J : Set ℝ} (S : Finset ι) (f : ι → ℝ → ℝ)
    (h : ∀ i ∈ S, BoundedOn J (f i)) : BoundedOn J (fun x => ∑ i ∈ S, f i x) := by
  induction S using Finset.induction_on with
  | empty => simpa using BoundedOn.const J 0
  | insert i S hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (mem_insert_self _ _)).add (ih fun j hj => h j (mem_insert_of_mem hj))

private theorem BoundedOn.integrable {a b : ℝ} {f : ℝ → ℝ}
    (hf : BoundedOn (Icc a b) f) : IntegrableOn f (Icc a b) := by
  obtain ⟨hm, C, _, hb⟩ := hf
  refine IntegrableOn.of_bound measure_Icc_lt_top hm.aestronglyMeasurable C ?_
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Icc] with x hx
  simpa [Real.norm_eq_abs] using hb x hx

private theorem boundedExp (a b : ℝ) : BoundedOn (Icc a b) exp :=
  ⟨continuous_exp.measurable, exp b, (exp_pos _).le, fun x hx => by
    rw [abs_of_pos (exp_pos _)]
    exact exp_le_exp.mpr hx.2⟩

private theorem boundedSlope (a b : ℝ) : BoundedOn (Icc a b) (fun x => x / 24) := by
  refine ⟨measurable_id.div_const _, (|a| + |b|) / 24, by positivity, fun x hx => ?_⟩
  rw [abs_div, abs_of_pos (by norm_num : (0:ℝ) < 24)]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  exact abs_le.mpr ⟨by linarith [hx.1, neg_abs_le a, abs_nonneg b],
    by linarith [hx.2, le_abs_self b, abs_nonneg a]⟩

private theorem boundedState (P : PlaceChoices) (T a b : ℝ) (z : Label → ℝ)
    (s : Bool) (i : Label) : BoundedOn (Icc a b) (fun x => sieveState P T a z s x i) := by
  have hhead : BoundedOn (Icc a b)
      (fun x => ∑ p ∈ cut (sample (cutoff T)) s x, classWeight P i.1 i.2 p) := by
    simp only [cut, Finset.sum_filter]
    apply BoundedOn.sum
    intro p _
    cases s
    · exact BoundedOn.iteConst (E := Ioi (log p)) measurableSet_Ioi _
    · exact BoundedOn.iteConst (E := Ici (log p)) measurableSet_Ici _
  have htail : BoundedOn (Icc a b) (fun x => errorVec P T a x s i) := by
    unfold errorVec budget
    apply BoundedOn.sum
    intro p _
    apply BoundedOn.sum
    intro k _
    unfold extra
    let E : Set ℝ :=
      {x | p.Prime ∧ p ≠ 23 ∧ unit12 p ∧ 2 ≤ k ∧ a ≤ (k:ℝ) * log p ∧
        (k:ℝ)*log p ≤ x ∧ (s = true ∨ (k:ℝ)*log p < x)}
    have hE : MeasurableSet E := by
      have hfixed : MeasurableSet {_x : ℝ | p.Prime ∧ p ≠ 23 ∧ unit12 p ∧ 2 ≤ k ∧
          a ≤ (k:ℝ) * log p} := MeasurableSet.const _
      have hweak : MeasurableSet {x : ℝ | (k:ℝ) * log p ≤ x} := measurableSet_Ici
      have hstrict : MeasurableSet {x : ℝ | (k:ℝ) * log p < x} := measurableSet_Ioi
      have hclosed : MeasurableSet {_x : ℝ | s = true} := MeasurableSet.const _
      simpa only [E, Set.ofPred_and, Set.ofPred_or, Set.inter_assoc] using
        hfixed.inter (hweak.inter (hclosed.union hstrict))
    convert BoundedOn.iteConst hE (coeff p k * four (pick i ∘ paint) (atPrime P p) k) using 1
    funext x
    by_cases hx : x ∈ E
    · have h := hx
      change p.Prime ∧ p ≠ 23 ∧ unit12 p ∧ 2 ≤ k ∧ a ≤ (k:ℝ) * log p ∧
        (k:ℝ)*log p ≤ x ∧ (s = true ∨ (k:ℝ)*log p < x) at h
      simp only [ite_eq_left hx, ite_eq_left h]
    · have h := hx
      change ¬ (p.Prime ∧ p ≠ 23 ∧ unit12 p ∧ 2 ≤ k ∧ a ≤ (k:ℝ) * log p ∧
        (k:ℝ)*log p ≤ x ∧ (s = true ∨ (k:ℝ)*log p < x)) at h
      simp only [ite_eq_right hx, ite_eq_right h]
  exact ((hhead.sub (boundedSlope a b)).sub (BoundedOn.const _ (z i))).add htail

theorem totalPower_integrableOn (P : PlaceChoices) (T a b : ℝ) (z : Label → ℝ) (s : Bool) :
    IntegrableOn (totalPower P T a z s) (Icc a b) := by
  unfold totalPower
  simp only [parseval, norm2]
  apply BoundedOn.integrable
  apply (boundedExp a b).mul ((BoundedOn.const _ 24).mul ?_)
  apply BoundedOn.sum
  intro i _
  rw [show (fun x => size i * (sieveState P T a z s x i)^2) =
      (fun x => size i * (sieveState P T a z s x i * sieveState P T a z s x i)) by
    funext x
    rw [pow_two]]
  exact (BoundedOn.const _ _).mul ((boundedState P T a b z s i).mul (boundedState P T a b z s i))

/-- Outside the finitely many ordinates of the two budgets, the two cuts coincide. -/
theorem sieveState_ae_cut (P : PlaceChoices) (T a : ℝ) (z : Label → ℝ) :
    sieveState P T a z false =ᵐ[(volume : Measure ℝ)] sieveState P T a z true := by
  let head := (sample (cutoff T)).image (fun p : ℕ => log p)
  let tail := (bases T).biUnion fun p : ℕ => (exps T p).image (fun k : ℕ => (k:ℝ) * log p)
  have hnull : ∀ᵐ x ∂(volume : Measure ℝ), x ∉ head ∪ tail := by
    apply ae_iff.mpr
    simp only [not_not]
    change volume (↑(head ∪ tail) : Set ℝ) = 0
    exact
      (head ∪ tail).finite_toSet.measure_zero (volume : Measure ℝ)
  filter_upwards [hnull] with x hx
  have hhead : cut (sample (cutoff T)) false x = cut (sample (cutoff T)) true x := by
    ext p
    simp only [cut, mem_filter, Bool.false_eq_true, ite_false, ite_true]
    constructor
    · exact fun ⟨hp, hl⟩ => ⟨hp, hl.le⟩
    · intro ⟨hp, hl⟩
      refine ⟨hp, lt_of_le_of_ne hl ?_⟩
      intro he
      exact hx (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨p, hp, he⟩))
  have htail (i : Label) : errorVec P T a x false i = errorVec P T a x true i := by
    unfold errorVec budget
    refine sum_congr rfl fun p hp => sum_congr rfl fun k hk => ?_
    have hne : (k:ℝ) * log p ≠ x := by
      intro he
      exact hx (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨p, hp, Finset.mem_image.mpr ⟨k, hk, he⟩⟩))
    unfold extra
    simp only [Bool.false_eq_true, false_or, true_or, and_true]
    by_cases hw : (k:ℝ) * log p ≤ x
    · simp only [hw, lt_of_le_of_ne hw hne, and_true]
    · simp only [hw, false_and, and_false, ite_false]
  funext i
  change state P (cutoff T) z false x i + errorVec P T a x false i =
    state P (cutoff T) z true x i + errorVec P T a x true i
  rw [htail, state, state, hhead]

theorem totalPower_ae_cut (P : PlaceChoices) (T a : ℝ) (z : Label → ℝ) :
    totalPower P T a z false =ᵐ[(volume : Measure ℝ)] totalPower P T a z true := by
  filter_upwards [sieveState_ae_cut P T a z] with x hx
  simp only [totalPower, hx]

/-- Both endpoint values are controlled by this pointwise envelope. -/
def powerEnvelope (P : PlaceChoices) (T a : ℝ) (z : Label → ℝ) (x : ℝ) :=
  max (totalPower P T a z false x) (totalPower P T a z true x)

theorem powerEnvelope_integrableOn (P : PlaceChoices) (T a b : ℝ) (z : Label → ℝ) :
    IntegrableOn (powerEnvelope P T a z) (Icc a b) :=
  (totalPower_integrableOn P T a b z false).sup (totalPower_integrableOn P T a b z true)

theorem powerEnvelope_integral (P : PlaceChoices) (T a b : ℝ) (z : Label → ℝ) :
    (∫ x in Icc a b, powerEnvelope P T a z x) = ∫ x in Icc a b, totalPower P T a z true x := by
  apply integral_congr_ae
  filter_upwards [(totalPower_ae_cut P T a z).restrict (s := Icc a b)] with x hx
  simp only [powerEnvelope, hx, max_self]

/-- The mass of the exponential integration weight. -/
def expMass (a b : ℝ) : ℝ := ∫ x in Icc a b, exp x

theorem expMass_pos {a b : ℝ} (hab : a < b) : 0 < expMass a b := by
  unfold expMass
  rw [setIntegral_pos_iff_support_of_nonneg_ae
    (ae_of_all _ (fun x => (exp_pos x).le)) (boundedExp a b).integrable]
  have hsupport : Function.support exp = Set.univ := by
    ext x
    simp [Function.mem_support, (exp_pos x).ne']
  rw [hsupport, Set.univ_inter, Real.volume_Icc]
  exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)

/-- Weighted coordinate means of the zero-offset closed cut. -/
def optimalOffset (P : PlaceChoices) (T a b : ℝ) (i : Label) : ℝ :=
  (∫ x in Icc a b, exp x * sieveState P T a 0 true x i) / expMass a b

def integratedPower (P : PlaceChoices) (T a b : ℝ) (z : Label → ℝ) (s : Bool) : ℝ :=
  ∫ x in Icc a b, totalPower P T a z s x

def optimalEnergy (P : PlaceChoices) (T a b : ℝ) : ℝ :=
  integratedPower P T a b (optimalOffset P T a b) true

theorem sieveState_sub_offset (P : PlaceChoices) (T a : ℝ) (z : Label → ℝ)
    (s : Bool) (x : ℝ) (i : Label) :
    sieveState P T a z s x i = sieveState P T a 0 s x i - z i := by
  change state P (cutoff T) z s x i + _ = state P (cutoff T) 0 s x i + _ - z i
  simp only [state, Pi.zero_apply, sub_zero]
  ring

theorem integratedPower_cut_eq (P : PlaceChoices) (T a b : ℝ) (z : Label → ℝ) (s : Bool) :
    integratedPower P T a b z s = integratedPower P T a b z true := by
  cases s
  · exact integral_congr_ae (totalPower_ae_cut P T a z).restrict
  · rfl

private theorem weightedSquare (a b : ℝ) {g : ℝ → ℝ} (hg : BoundedOn (Icc a b) g)
    (z : ℝ) : BoundedOn (Icc a b) (fun x => exp x * (g x - z)^2) := by
  simp only [pow_two]
  have h := hg.sub (BoundedOn.const _ z)
  exact (boundedExp a b).mul (h.mul h)

private theorem weightedSquare_split {a b : ℝ} (hab : a < b) {g : ℝ → ℝ}
    (hg : BoundedOn (Icc a b) g) (z : ℝ) :
    let c := (∫ x in Icc a b, exp x * g x) / expMass a b
    (∫ x in Icc a b, exp x * (g x - z)^2) =
      (∫ x in Icc a b, exp x * (g x - c)^2) + expMass a b * (z - c)^2 := by
  dsimp only
  let c := (∫ x in Icc a b, exp x * g x) / expMass a b
  change _ = (∫ x in Icc a b, exp x * (g x - c)^2) + expMass a b * (z - c)^2
  have he := boundedExp a b
  have hgc := (he.mul (hg.sub (BoundedOn.const _ c))).integrable
  have hcancel : (∫ x in Icc a b, exp x * (g x - c)) = 0 := by
    simp_rw [mul_sub]
    rw [integral_sub (he.mul hg).integrable (he.mul (BoundedOn.const _ c)).integrable,
      integral_mul_const]
    change (∫ x in Icc a b, exp x * g x) - expMass a b * c = 0
    rw [mul_comm (expMass a b), show c * expMass a b = _ from
      div_mul_cancel₀ _ (expMass_pos hab).ne', sub_self]
  calc
    _ = ∫ x in Icc a b, (exp x * (g x - c)^2 +
        (exp x * (g x - c)) * (2 * (c - z))) + exp x * (z - c)^2 := by
      apply integral_congr_ae
      exact ae_of_all _ fun x => by ring
    _ = _ := by
      let f₁ := fun x => exp x * (g x - c)^2
      let f₂ := fun x => (exp x * (g x - c)) * (2 * (c - z))
      let f₃ := fun x => exp x * (z - c)^2
      have h₁ : IntegrableOn f₁ (Icc a b) := (weightedSquare a b hg c).integrable
      have h₂ : IntegrableOn f₂ (Icc a b) := hgc.mul_const _
      have h₃ : IntegrableOn f₃ (Icc a b) := he.integrable.mul_const _
      calc
        _ = (∫ x in Icc a b, f₁ x + f₂ x) + (∫ x in Icc a b, f₃ x) :=
          integral_add (h₁.add h₂) h₃
        _ = _ := by
          rw [integral_add h₁ h₂]
          simp only [f₁, f₂, f₃, integral_mul_const, hcancel, zero_mul, add_zero, expMass]

private theorem integratedPower_classes (P : PlaceChoices) (T a b : ℝ) (z : Label → ℝ) :
    integratedPower P T a b z true =
      24 * ∑ i ∈ labels, size i * (∫ x in Icc a b,
        exp x * (sieveState P T a 0 true x i - z i)^2) := by
  let f (i : Label) (x : ℝ) := exp x * (sieveState P T a 0 true x i - z i)^2
  have hf (i : Label) : IntegrableOn (f i) (Icc a b) :=
    (weightedSquare a b (boundedState P T a b 0 true i) (z i)).integrable
  calc
    _ = ∫ x in Icc a b, 24 * ∑ i ∈ labels, size i * f i x := by
      apply integral_congr_ae
      refine ae_of_all _ fun x => ?_
      simp only [totalPower, parseval, norm2, sieveState_sub_offset P T a z, f]
      rw [mul_left_comm, Finset.mul_sum]
      congr 1
      exact sum_congr rfl fun _ _ => by ring
    _ = _ := by
      rw [integral_const_mul, integral_finsetSum labels (fun i _ => (hf i).const_mul (size i))]
      simp only [integral_const_mul, f]

/-- The same exact completion of squares holds for each cut. -/
theorem integratedPower_split (P : PlaceChoices) (T : ℝ) {a b : ℝ} (hab : a < b)
    (z : Label → ℝ) (s : Bool) :
    integratedPower P T a b z s = optimalEnergy P T a b +
      24 * expMass a b * norm2 (fun i => z i - optimalOffset P T a b i) := by
  rw [integratedPower_cut_eq P T a b z s, optimalEnergy, integratedPower_classes,
    integratedPower_classes, norm2]
  have h (i : Label) : (∫ x in Icc a b,
      exp x * (sieveState P T a 0 true x i - z i)^2) =
      (∫ x in Icc a b, exp x * (sieveState P T a 0 true x i - optimalOffset P T a b i)^2) +
        expMass a b * (z i - optimalOffset P T a b i)^2 :=
    weightedSquare_split hab (boundedState P T a b 0 true i) (z i)
  have hswap (i : Label) : size i * (expMass a b * (z i - optimalOffset P T a b i)^2) =
      expMass a b * (size i * (z i - optimalOffset P T a b i)^2) := mul_left_comm _ _ _
  simp only [h, mul_add, hswap, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

theorem optimalEnergy_le (P : PlaceChoices) (T : ℝ) {a b : ℝ} (hab : a < b)
    (z : Label → ℝ) (s : Bool) :
    optimalEnergy P T a b ≤ integratedPower P T a b z s := by
  rw [integratedPower_split P T hab z s]
  exact le_add_of_nonneg_right (mul_nonneg (by positivity [expMass_pos hab]) (norm2_nonneg _))

/-- Equality determines precisely the twelve active coordinates of the offset. -/
theorem integratedPower_eq_optimalEnergy_iff (P : PlaceChoices) (T : ℝ)
    {a b : ℝ} (hab : a < b) (z : Label → ℝ) (s : Bool) :
    integratedPower P T a b z s = optimalEnergy P T a b ↔
      ∀ i ∈ labels, z i = optimalOffset P T a b i := by
  rw [integratedPower_split P T hab z s, add_eq_left,
    mul_eq_zero, or_iff_right (mul_ne_zero (by norm_num) (expMass_pos hab).ne'), norm2,
    sum_eq_zero_iff_of_nonneg (fun i _ => mul_nonneg (zero_le_one.trans (size_min i)) (sq_nonneg _))]
  refine forall₂_congr fun i _ => ?_
  have hs : size i ≠ 0 := (zero_lt_one.trans_le (size_min i)).ne'
  simp only [mul_eq_zero, hs, false_or, pow_eq_zero_iff (by decide : (2:ℕ) ≠ 0), sub_eq_zero]

theorem cofinal_optimalEnergy (P : PlaceChoices) {δ B l : ℝ} (hd : 0 < δ) (hd' : δ < 1/1000)
    (hB : 0 < B) (hl : 0 < l)
    (h : ∀ t : ℝ, ∃ T ≥ t,
      B * optimalEnergy P T (T-2*radius T δ) (T+2*radius T δ+l) ≤ 3/4*l^2*exp (2*δ*T)) :
    ∀ t : ℝ, ∃ T ≥ t, 0 ≤ T ∧ Good P δ B l T := by
  apply cofinal_mean P hd hd' hB hl
  intro t
  obtain ⟨T, hT, hE⟩ := h t
  let a := T - 2 * radius T δ
  let b := T + 2 * radius T δ + l
  let z := optimalOffset P T a b
  refine ⟨T, hT, z, powerEnvelope P T a z, powerEnvelope_integrableOn P T a b z, ?_, ?_⟩
  · intro x _ s
    cases s
    · exact le_max_left _ _
    · exact le_max_right _ _
  · rw [powerEnvelope_integral]
    exact hE

private theorem boundedChannel (P : PlaceChoices) (T a b : ℝ) (z : Label → ℝ)
    (s : Bool) (k : Idx) :
    BoundedOn (Icc a b) (fun x => channel (sieveState P T a z s x) k) := by
  unfold channel
  apply BoundedOn.sum
  intro i _
  exact ((BoundedOn.const _ _).mul (boundedState P T a b z s i)).mul (BoundedOn.const _ _)

theorem channelPower_integrableOn (P : PlaceChoices) (T a b : ℝ) (z : Label → ℝ)
    (s : Bool) (k : Idx) :
    IntegrableOn (fun x => exp x * (channel (sieveState P T a z s x) k)^2) (Icc a b) := by
  have h := boundedChannel P T a b z s k
  simpa only [pow_two] using ((boundedExp a b).mul (h.mul h)).integrable

theorem channel_sub (u v : Label → ℝ) (k : Idx) :
    channel (fun i => u i - v i) k = channel u k - channel v k := by
  simp only [channel, mul_sub, sub_mul, sum_sub_distrib]

theorem channel_optimalOffset (P : PlaceChoices) (T a b : ℝ) (k : Idx) :
    channel (optimalOffset P T a b) k =
      (∫ x in Icc a b, exp x * channel (sieveState P T a 0 true x) k) / expMass a b := by
  let f (i : Label) (x : ℝ) := exp x * sieveState P T a 0 true x i
  have hf (i : Label) : IntegrableOn (f i) (Icc a b) :=
    ((boundedExp a b).mul (boundedState P T a b 0 true i)).integrable
  have hfun : (fun x => exp x * channel (sieveState P T a 0 true x) k) =
      (fun x => ∑ i ∈ labels, (size i * M (ix i) k) * f i x) := by
    funext x
    simp only [channel, Finset.mul_sum, f]
    exact sum_congr rfl fun _ _ => by ring
  rw [hfun, integral_finsetSum labels (fun i _ => (hf i).const_mul _), Finset.sum_div]
  simp only [channel, optimalOffset, integral_const_mul, f]
  exact sum_congr rfl fun _ _ => by ring

/-- Each spectral coordinate is centered at its own weighted mean. -/
theorem optimalEnergy_channels (P : PlaceChoices) (T a b : ℝ) :
    optimalEnergy P T a b = ∑ k, ∫ x in Icc a b, exp x *
      (channel (sieveState P T a 0 true x) k -
        (∫ y in Icc a b, exp y * channel (sieveState P T a 0 true y) k) / expMass a b)^2 := by
  unfold optimalEnergy integratedPower totalPower
  simp only [Finset.mul_sum]
  rw [integral_finsetSum _ fun k _ => channelPower_integrableOn P T a b _ true k]
  refine sum_congr rfl fun k _ => ?_
  apply integral_congr_ae
  refine ae_of_all _ fun x => ?_
  have hz : sieveState P T a (optimalOffset P T a b) true x =
      fun i => sieveState P T a 0 true x i - optimalOffset P T a b i :=
    funext fun i => sieveState_sub_offset P T a _ true x i
  dsimp only
  rw [hz, channel_sub, channel_optimalOffset]

theorem optimalOffset_eq_average (P : PlaceChoices) (T a b : ℝ) (s : Bool) (i : Label) :
    optimalOffset P T a b i =
      (∫ x in Icc a b, exp x * sieveState P T a 0 s x i) / expMass a b := by
  cases s
  · unfold optimalOffset
    congr 1
    apply integral_congr_ae
    filter_upwards [(sieveState_ae_cut P T a 0).restrict (s := Icc a b)] with x hx
    rw [hx]
  · rfl

/-- On a positive-length interval, an envelope with a given weighted integral bound
exists exactly when the optimally centered integral has that bound. -/
theorem optimalEnergy_bound_iff (P : PlaceChoices) (T : ℝ) {a b B C : ℝ}
    (hab : a < b) (hB : 0 ≤ B) :
    B * optimalEnergy P T a b ≤ C ↔
      ∃ (z : Label → ℝ) (f : ℝ → ℝ), IntegrableOn f (Icc a b) ∧
        (∀ x ∈ Icc a b, ∀ s, totalPower P T a z s x ≤ f x) ∧
        B * (∫ x in Icc a b, f x) ≤ C := by
  constructor
  · intro h
    let z := optimalOffset P T a b
    refine ⟨z, powerEnvelope P T a z, powerEnvelope_integrableOn P T a b z, ?_, ?_⟩
    · intro x _ s
      cases s
      · exact le_max_left _ _
      · exact le_max_right _ _
    · rw [powerEnvelope_integral]
      exact h
  · rintro ⟨z, f, hf, hbound, hcost⟩
    have hm : integratedPower P T a b z true ≤ ∫ x in Icc a b, f x :=
      setIntegral_mono_on (totalPower_integrableOn P T a b z true) hf
        measurableSet_Icc (fun x hx => hbound x hx true)
    exact (mul_le_mul_of_nonneg_left ((optimalEnergy_le P T hab z true).trans hm) hB).trans hcost

end
end CylinderBand.Twelve




#print axioms CylinderBand.Twelve.totalPower_integrableOn

#print axioms CylinderBand.Twelve.sieveState_ae_cut
#print axioms CylinderBand.Twelve.totalPower_ae_cut
#print axioms CylinderBand.Twelve.powerEnvelope_integrableOn
#print axioms CylinderBand.Twelve.powerEnvelope_integral
#print axioms CylinderBand.Twelve.expMass_pos
#print axioms CylinderBand.Twelve.sieveState_sub_offset
#print axioms CylinderBand.Twelve.integratedPower_cut_eq
#print axioms CylinderBand.Twelve.integratedPower_split
#print axioms CylinderBand.Twelve.optimalEnergy_le
#print axioms CylinderBand.Twelve.integratedPower_eq_optimalEnergy_iff
#print axioms CylinderBand.Twelve.cofinal_optimalEnergy
#print axioms CylinderBand.Twelve.channelPower_integrableOn
#print axioms CylinderBand.Twelve.channel_sub
#print axioms CylinderBand.Twelve.channel_optimalOffset
#print axioms CylinderBand.Twelve.optimalEnergy_channels
#print axioms CylinderBand.Twelve.optimalOffset_eq_average
#print axioms CylinderBand.Twelve.optimalEnergy_bound_iff
-- Lean prints the mangled internal names for the private helper proofs.
 #print axioms CylinderBand.Twelve.BoundedOn.const
 #print axioms CylinderBand.Twelve.BoundedOn.iteConst
 #print axioms CylinderBand.Twelve.BoundedOn.add
 #print axioms CylinderBand.Twelve.BoundedOn.sub
 #print axioms CylinderBand.Twelve.BoundedOn.mul
 #print axioms CylinderBand.Twelve.BoundedOn.sum
 #print axioms CylinderBand.Twelve.BoundedOn.integrable
 #print axioms CylinderBand.Twelve.boundedExp
 #print axioms CylinderBand.Twelve.boundedSlope
 #print axioms CylinderBand.Twelve.boundedState
 #print axioms CylinderBand.Twelve.weightedSquare
 #print axioms CylinderBand.Twelve.weightedSquare_split
 #print axioms CylinderBand.Twelve.integratedPower_classes
 #print axioms CylinderBand.Twelve.boundedChannel
