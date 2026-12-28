import WingCone

/-! ## Two-page comparison for any inward slope between zero and one

Adapted from FieldTarget.AxisMirror, Reflection/Mirror/Cross and Bound, OpenAI math revision
0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.
The plane calibration and wire theorem are reused directly. The roof and the mixed increment vary with δ.
-/
noncomputable section
set_option linter.concreteInstances false
set_option maxRecDepth 5000
set_option maxHeartbeats 950000
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate
open OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror
open OAI.NumberTheory.ExtendedRiemannHypothesis (PlanePrice trivAV angular width_eq_angular View)
open Filter Topology MeasureTheory
open scoped RealInnerProductSpace
open OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection
open FieldTarget.AxisMirror (Measured calibrated wire_price not_number_field pos_log_q)
namespace FieldTarget.WingMirror
attribute [local instance] priceCorrespondence labelCopyBound
section Mixed
open CAT
variable {δ T : ℝ} {K₀ K₁ S : Finset Plane}

variable {K : Type} [Field K]

/-- Mixed increment comparison in a CAT(0) price space with two pages. -/
private lemma mixed_le_of_isometry {X : Type} [MetricSpace X] [Space X] [DecidableEq X]
    (h : Wing.Corners δ T K₀ K₁ S) (p : Price K X) (hd : p.d = dist)
    {f g : Plane → X} (hf : Isometry f) (hg : Isometry g)
    (plane : ∀ A : Finset Plane, wid p (A.image f) = Flat.width A)
    (hag : ∀ x ∈ S, f x = g x) (htip : dist (f tip) (g tip) = 2) :
    Wing.mixed δ T K₀ K₁ + Flat.width K₁ ≤ wid p (insert (g (Wing.reveal δ)) (K₁.image f)) := by
  have hT := h.one_le
  have h0 := h.lo
  have h1 := h.hi
  obtain ⟨a, b, ha, hb, ha', hb', hK⟩ := h.axis
  obtain ⟨chart, hd_chart, upper, lower⟩ :=
    strip_chart hf hg (by linarith : a < 0) (by linarith : 0 < b)
      (hag _ ha') (hag _ hb') htip

  -- Width calculations in the unfolded strip.
  have hD : Wing.edge δ T ∈ vertical a b := by
    change T - δ ∈ Set.Icc _ _
    constructor <;> linarith
  have hr : Wing.back δ ∈ vertical a b := by
    change -δ ∈ Set.Icc _ _
    constructor <;> linarith
  have hB : ((insert (Wing.back δ) K₀ : Finset Plane) : Set Plane) ⊆ vertical a b := by
    rw [Finset.coe_insert]
    exact Set.insert_subset hr fun _ hx => hK _ hx
  have him : (insert (Wing.back δ) K₀).image chart =
      insert (g (Wing.reveal δ)) (K₀.image f) := by
    rw [Finset.image_insert, lower _ hr (by simp [Wing.back]), Wing.back_eq]
    rw [Finset.image_congr (show Set.EqOn chart f K₀ from
      fun _ hx => upper _ (hK _ hx) (h.upper _ hx))]

  have hflat (A : Finset Plane) (ha : (A : Set Plane) ⊆ vertical a b) (ho : 0 ∈ A) :
      wid p (A.image chart) = Flat.width A :=
    (AxisTranslation.across p A ha ho (f := chart) (g := f) (by rwa [hd])
      (by rw [hd]; exact fun x _ y _ => hf.dist_eq x y) upper).trans (plane A)
  have ho : 0 ∈ insert (Wing.back δ) K₀ := Finset.mem_insert_of_mem h.origin
  unfold Wing.mixed
  rw [← hflat _ hB ho, ← hflat (insert (Wing.edge δ T) (insert (Wing.back δ) K₀))
      (by rw [Finset.coe_insert]; exact Set.insert_subset hD hB) (Finset.mem_insert_of_mem ho),
    Finset.image_insert, him, upper _ hD (by simp [Wing.edge]),
    ← plane, Finset.image_insert]

  -- Submodularity across the two pages.
  let V := g (Wing.reveal δ)
  let D := f (Wing.edge δ T)
  have hs : insert V (K₀.image f) ⊆ insert V (K₁.image f) :=
    Finset.insert_subset_insert _ (Finset.image_subset_image h.subset)
  have hm : wid p (insert D (K₁.image f)) ≤ wid p (insert D (insert V (K₁.image f))) :=
    AxisTranslation.mono p (Finset.insert_subset_insert _ (Finset.subset_insert _ _))
  linarith only [AxisTranslation.increment p (Finset.insert_nonempty _ _) hs D, hm]

/-- Mixed increment comparison on `Pages`. -/
theorem measured_mixed (h : Wing.Corners δ T K₀ K₁ S)
    (p : Price K Plane) (hd : p.d = dist) (measured : Measured p) (q : Price K (Pages S))
    (h₁ : q.pull (page1 S) = p) (h₂ : q.pull (page2 S) = p)
    (htip : q.d (page1 S tip) (page2 S tip) = 2) :
    Wing.mixed δ T K₀ K₁ + Flat.width K₁ ≤
      wid q (insert (page2 S (Wing.reveal δ)) (K₁.image (page1 S))) := by
  classical
  obtain ⟨X, _, _, _, r, i, hd', rfl⟩ := priceHull.hull q
  have iso (j : Plane → Pages S) (hj : (r.pull i).pull j = p) : Isometry (i ∘ j) := by
    apply isometry_iff_dist_eq.mpr
    intro x y
    rw [← hd, ← hj, Price.d_pull, Price.d_pull, hd']
    rfl
  rw [Price.d_pull, hd'] at htip
  rw [← AxisTranslation.image, Finset.image_insert, Finset.image_image]
  exact mixed_le_of_isometry (g := i ∘ page2 S)
    h r hd' (iso (page1 S) h₁) (iso (page2 S) h₂)
    (fun A => by
      rw [← Finset.image_image, AxisTranslation.image, AxisTranslation.image, h₁, measured A])
    (fun x hx => congrArg i (page_eq hx)) htip

end Mixed

section Double

variable {K : Type} [Field K] [Finite K] {δ T : ℝ} {K₀ K₁ S : Finset Plane}

def sites (δ : ℝ) (K₁ S : Finset Plane) : Option K₁ → Pages S :=
  Twist.double Subtype.val (Wing.reveal δ) S


/-- The unfolding lower bound on the doubled diagonal (in bits). -/
lemma lower (h : Wing.Corners δ T K₀ K₁ S) (p : TensorPrice.Price K Plane) (hd : p.d = dist)
    (measured : Measured p) {t : Obj K (Pages S) → ℝ} (ht : Twist.Laws p t) :
    (Wing.mixed δ T K₀ K₁ + Flat.width K₁) * bits K ≤ t (Raw.label K (sites δ K₁ S) K).obj := by
  classical
  obtain ⟨r, h₁, h₂, htip, hprice⟩ := unfold_pages not_number_field h.controls p hd ht _
    (Raw.label_ne K (sites δ K₁ S) K)
  apply le_trans _ hprice
  have hr : Set.range (sites δ K₁ S) =
      (insert (page2 S (Wing.reveal δ)) (K₁.image (page1 S)) : Finset (Pages S)) := by
    ext
    simp [Set.mem_range, sites, Twist.double, Option.exists, eq_comm]
  rw [r.label, ← AxisTranslation.eq_width r _ _ hr]
  exact mul_le_mul_of_nonneg_right (measured_mixed h p hd measured r h₁ h₂ htip) (bits_nonneg _)

end Double


/-- The limit exists and is bounded below by the truncated angular integral,
for the normalized mirror cost `Cₙ / (n log q)`. -/
lemma mirror_limit {q : ℕ} [Fact q.Prime] (J : PlanePrice (trivAV (ZMod q)))
    {δ T : ℝ} {K₀ K₁ S : Finset Plane} (h : Wing.Corners δ T K₀ K₁ S) :
    ∃ z,
      (∫ P in {P : Plane | (0 < P 0 ∧ δ * P 0 < P 1) ∧ P 1 ≤ T * P 0}, (P 1 - δ * P 0) ∂angular)
        ≤ z ∧
      Tendsto (fun n =>
        (J.center (baseView q n S K₁ ⊔ View.copy (Wing.reveal δ) permuted) -
         J.center (baseView q n S K₁)) / (n * Real.log q)) atTop (𝓝 z) := by
  have hk := h.subset h.origin
  have : Nonempty (↥K₁) := ⟨⟨0, hk⟩⟩
  have hb : Wing.reveal δ ∉ S := fun hx => by
    have := h.lower _ hx
    norm_num [Wing.reveal] at this
  let p := J.toTensorPrice not_number_field
  have hd : p.d = dist := J.toTensorPrice_d _
  have measured : Measured p := calibrated J _
  let t := Twist.twistPrice (S := S) p
  have : Nonempty ↥S := ⟨⟨0, h.shared⟩⟩
  have ht : Twist.Laws p t :=
    ⟨Twist.twistPrice_laws p entropyCopyLaw, wire_price entropyCopyLaw h.controls p hd measured⟩
  have bq : bits (ZMod q) = Real.log q / Real.log 2 := by
    rw [bits, Real.logb, Nat.card_zmod]
  have lq := pos_log_q (q := q)
  have l₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)

  refine ⟨t (Raw.label (ZMod q) (sites δ K₁ S) (ZMod q)).obj / bits (ZMod q) - Flat.width K₁,
    (Wing.truncated_le_mixed h).trans (le_sub_iff_add_le.mpr ?_), ?_⟩
  · exact (le_div_iff₀ (by rw [bq]; positivity)).mpr (lower h p hd measured ht)

  -- The limit formula for the twist gives exactly convergence of the revealed cost,
  -- after converting bits to nats and subtracting both independent diagonal prices.
  apply (((Twist.mirror_limit p entropyCopyLaw (Subtype.val : K₁ → Plane) _ hb (ZMod q)).div_const
    (bits (ZMod q))).sub_const (Flat.width K₁)).congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  let y := rawAfter q n S K₁ (Wing.reveal δ)
  have pr : p y.obj = J.real y.lay y.val / Real.log 2 :=
    J.toTensorPrice_apply _ y.lay y.val
  change ((p y.obj - _) / _) / _ - _ = _
  rw [pr, center_after J h.shared hk, center_base J h.shared hk,
    measured S, bq, bits, Real.logb]
  field_simp
  ring

/-- Mirror bound from unfolding and twist. -/
theorem mirror : Wing.Bound := by
  intro q _ J δ T K₀ K₁ S h
  obtain ⟨z, hz, ht⟩ := mirror_limit J h
  have hT : 0 < T := lt_of_lt_of_le zero_lt_one h.one_le
  have slack :=
    lt_of_lt_of_le (sub_lt_sub_left
      (div_lt_div_of_pos_right (by norm_num : (4 : ℝ) < 5) hT) _)
      ((Wing.full_le_truncated h.lo hT).trans hz)
  filter_upwards [eventually_gt_atTop (0 : ℕ), ht.eventually (le_mem_nhds slack)] with n hn hle
  rw [← mul_assoc]
  exact (le_div_iff₀' (mul_pos (by positivity) pos_log_q)).mp hle

#print axioms measured_mixed
#print axioms mirror_limit
#print axioms mirror
end FieldTarget.WingMirror
