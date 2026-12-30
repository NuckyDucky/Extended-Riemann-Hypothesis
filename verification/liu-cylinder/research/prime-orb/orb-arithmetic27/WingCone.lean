import AxisMirror

/-! ## Sliding the lower edge of the reflected cone

Adapted from Reflection/Mirror/{Data,Cross,Gain,Spec}, OpenAI math revision
0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.
The reveal and the horizontal increment use the same slope δ of the input wall.
-/
noncomputable section
set_option linter.concreteInstances false
set_option maxRecDepth 5000
set_option maxHeartbeats 950000

open OAI.NumberTheory.Transcendence.Tensor Flat.Cap MeasureTheory
open scoped RealInnerProductSpace
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Wing
open Mirror (Controls reflY baseView permuted)

structure Corners (δ T : ℝ) (K₀ K₁ S : Finset Plane) : Prop where
  lo : 0 ≤ δ
  hi : δ ≤ 1
  one_le : 1 ≤ T
  origin : 0 ∈ K₀
  subset : K₀ ⊆ K₁
  upper : ∀ x ∈ K₀, 0 ≤ x 1
  zero_cone : ∀ P : Plane, 0 < P 0 → P 1 ≤ -(δ * P 0) → ∀ x ∈ K₀, ⟪P,x⟫ ≤ 0
  same_support : ∀ P : Plane, 0 < P 0 → -T * P 0 ≤ P 1 → ∀ x ∈ K₁, ∃ y ∈ K₀, ⟪P,x⟫ ≤ ⟪P,y⟫
  shared : 0 ∈ S
  lower : ∀ x ∈ S, x 1 ≤ 0
  axis : ∃ a b : ℝ, a ≤ -T ∧ T ≤ b ∧ !₂[a,0] ∈ S ∧ !₂[b,0] ∈ S ∧
    ∀ x ∈ K₀, x 0 ∈ Set.Icc a b

variable {T δ : ℝ} {K₀ K₁ S : Finset Plane}

lemma Corners.controls (h : Corners δ T K₀ K₁ S) : Controls S := by
  refine ⟨h.shared, h.lower, ?_⟩
  obtain ⟨a, b, ha, hb, ha', hb', -⟩ := h.axis
  refine ⟨_, ha', _, hb', fun he => ?_⟩
  have : a = b := congrArg (fun x : Plane => x 0) he
  linarith [h.one_le]

def reveal (δ : ℝ) : Plane := !₂[-δ, 1]
def back (δ : ℝ) : Plane := !₂[-δ, -1]
def edge (δ T : ℝ) : Plane := !₂[T - δ, 0]

lemma back_eq (δ : ℝ) : reflY (back δ) = reveal δ := by
  ext i; fin_cases i <;> simp [back, reveal]

def mixed (δ T : ℝ) (K₀ K₁ : Finset Plane) :=
  Flat.width (insert (edge δ T) K₁) - Flat.width K₁ -
    (Flat.width (insert (edge δ T) (insert (back δ) K₀)) -
      Flat.width (insert (back δ) K₀))

def cone (δ : ℝ) := {P : Plane | 0 < P 0 ∧ δ * P 0 < P 1}
def cut (δ T : ℝ) := cone δ ∩ {P | P 1 ≤ T * P 0}
def gain (δ : ℝ) (P : Plane) := P 1 - δ * P 0

lemma meas_cone (δ : ℝ) : MeasurableSet (cone δ) := by
  rw [cone, Set.ofPred_and]
  exact MeasurableSet.inter (measurableSet_lt measurable_const (by fun_prop))
    (measurableSet_lt (by fun_prop) (by fun_prop))

lemma meas_cut (δ T : ℝ) : MeasurableSet (cut δ T) :=
  (meas_cone δ).inter (measurableSet_le (by fun_prop) (by fun_prop))

lemma int_gain (δ : ℝ) : Integrable (gain δ) angular :=
  Continuous.integrable_angular (by unfold gain; fun_prop)

def inc (δ T : ℝ) (K : Finset Plane) (P : Plane) :=
  support (insert (edge δ T) K) (reflY P) - support K (reflY P)

lemma pointwise {s r a b : ℝ} (ha : 0 ≤ a)
    (hs : 0 < s → r ≤ T * s → b ≤ a)
    (hz : 0 < s → δ * s < r → a ≤ 0) (hT : δ ≤ T) :
    (if (0 < s ∧ δ * s < r) ∧ r ≤ T * s then r - δ * s else 0) ≤
      max ((T - δ) * s) b - b -
      (max ((T - δ) * s) (max (r - δ * s) a) - max (r - δ * s) a) := by
  rcases le_or_gt s 0 with hs' | hs'
  · have : (T - δ) * s ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hT) hs'
    grind
  grind

lemma integrand (h : Corners δ T K₀ K₁ S) (P : Plane) :
    (cut δ T).indicator (gain δ) P ≤ inc δ T K₁ P - inc δ T (insert (back δ) K₀) P := by
  have ne₀ : K₀.Nonempty := ⟨0, h.origin⟩
  have ne₁ := ne₀.mono h.subset
  have hax : ⟪edge δ T, reflY P⟫ = (T - δ) * P 0 := by
    simp [edge, PiLp.inner_apply, Fin.sum_univ_two, mul_comm]
  have href : ⟪back δ, reflY P⟫ = gain δ P := by
    simp [back, PiLp.inner_apply, Fin.sum_univ_two, gain]; ring
  rw [inc, inc, ins ne₁, ins (Finset.insert_nonempty ..), ins ne₀, hax, href]
  simp only [Set.indicator, cut, Set.mem_inter_iff, cone, Set.mem_ofPred_eq, gain]
  apply pointwise _ _ _ (h.hi.trans h.one_le)
  · simpa using le_support h.origin (reflY P)
  · intro hs hr
    rw [support, dite_eq_left ne₁]
    apply Finset.sup'_le
    intro x hx
    obtain ⟨y, hy, hxy⟩ := h.same_support (reflY P) hs (by simpa [neg_mul]) x hx
    rw [real_inner_comm x, real_inner_comm y] at hxy
    exact hxy.trans (le_support hy _)
  · intro hs hr
    rw [support, dite_eq_left ne₀]
    apply Finset.sup'_le
    intro x hx
    rw [real_inner_comm]
    exact h.zero_cone (reflY P) hs (by simpa using hr.le) x hx

lemma increment (δ T : ℝ) {K : Finset Plane} (hne : K.Nonempty) :
    Flat.width (insert (edge δ T) K) - Flat.width K = (∫ P, inc δ T K P ∂angular) ∧
    Integrable (inc δ T K) angular := by
  have hw {A : Finset Plane} (h : A.Nonempty) :
      Flat.width A = ∫ P, support A (reflY P) ∂angular := by
    rw [width_eq_angular h,
      (measurePreserving_angular reflY).integral_comp
        reflY.toHomeomorph.measurableEmbedding (support A)]
    simp [support, h]
  have hi {A : Finset Plane} (h : A.Nonempty) :
      Integrable (fun P => support A (reflY P)) angular := by
    apply Continuous.integrable_angular
    simp only [support, dite_eq_left h]
    exact Continuous.finset_sup'_apply _ fun _ _ => by fun_prop
  rw [hw (Finset.insert_nonempty ..), hw hne]
  exact ⟨(integral_sub (hi (Finset.insert_nonempty ..)) (hi hne)).symm,
    (hi (Finset.insert_nonempty ..)).sub (hi hne)⟩

/-- The truncated integral is bounded by the mixed increment. -/
theorem truncated_le_mixed (h : Corners δ T K₀ K₁ S) :
    (∫ P in {P : Plane | (0 < P 0 ∧ δ * P 0 < P 1) ∧ P 1 ≤ T * P 0}, (P 1 - δ * P 0) ∂angular)
      ≤ mixed δ T K₀ K₁ := by
  change (∫ P in cut δ T, gain δ P ∂angular) ≤ _
  obtain ⟨w, i⟩ := increment δ T ⟨0, h.subset h.origin⟩
  obtain ⟨w', i'⟩ := increment δ T (Finset.insert_nonempty (back δ) K₀)
  rw [mixed, w, w', ← integral_sub i i', ← integral_indicator (meas_cut δ T)]
  exact integral_mono ((int_gain δ).indicator (meas_cut _ _)) (i.sub i') (integrand h)

/-- Compare the full and truncated integrals, via a vertical strip bound. -/
theorem full_le_truncated (hδ : 0 ≤ δ) (hT : 0 < T) :
    (∫ P in {P : Plane | 0 < P 0 ∧ δ * P 0 < P 1}, (P 1 - δ * P 0) ∂angular) - 4 / T ≤
      ∫ P in {P : Plane | (0 < P 0 ∧ δ * P 0 < P 1) ∧ P 1 ≤ T * P 0}, (P 1 - δ * P 0) ∂angular := by
  let e : Plane := !₂[1, 0]
  let strip := {P | |⟪e, P⟫| ≤ 1 / T}
  have me : MeasurableSet strip :=
    measurableSet_le (by fun_prop) measurable_const
  have mw : MeasurableSet (cone δ \ cut δ T) :=
    (meas_cone δ).diff (meas_cut δ T)
  have hi := int_gain δ

  change (∫ P in cone δ, gain δ P ∂angular) - 4 / T ≤ ∫ P in cut δ T, gain δ P ∂angular
  rw [sub_le_comm, ← setIntegral_sdiff (meas_cut _ _) hi.integrableOn Set.inter_subset_left]
  calc
    _ ≤ ∫ _ in strip, (1 : ℝ) ∂angular := by
      rw [← integral_indicator mw, ← integral_indicator me]
      apply integral_mono_ae (hi.indicator mw) ((integrable_const _).indicator me)
      filter_upwards [ae_norm_angular] with P hnorm
      by_cases hm : P ∈ cone δ \ cut δ T
      · have hs : 0 < P 0 := hm.1.1
        have hex : T * P 0 < P 1 := lt_of_not_ge fun h => hm.2 ⟨hm.1, h⟩
        have hy : P 1 ≤ 1 := (le_abs_self _).trans (by
          simpa [hnorm] using PiLp.norm_apply_le P 1)
        have hm' : P ∈ strip := by
          have xe : ⟪e, P⟫ = P 0 := by simp [e, PiLp.inner_apply, Fin.sum_univ_two]
          change |⟪e, P⟫| ≤ 1 / T
          rw [xe, abs_of_pos hs, le_div_iff₀' hT]
          exact hex.le.trans hy
        rw [Set.indicator_of_mem hm, Set.indicator_of_mem hm']
        exact (sub_le_self _ (mul_nonneg hδ hs.le)).trans hy
      · rw [Set.indicator_of_notMem hm]
        simp only [Set.indicator]
        split <;> norm_num
    _ ≤ 4 / T := by
      rw [setIntegral_const, smul_eq_mul, mul_one, div_eq_mul_one_div]
      exact angular_real_strip_le
        (by simp [e, EuclideanSpace.norm_eq, Fin.sum_univ_two]) (by positivity)

open Filter in
def Bound : Prop :=
  ∀ {q : ℕ} [Fact q.Prime] (J : PlanePrice (trivAV (ZMod q)))
    {δ T : ℝ} {K₀ K₁ S : Finset Plane}, Corners δ T K₀ K₁ S →
    ∀ᶠ (n : ℕ) in atTop,
      n * (Real.log q *
        ((∫ P in {P : Plane | 0 < P 0 ∧ δ * P 0 < P 1}, (P 1 - δ * P 0) ∂angular) - 5 / T)) ≤
      J.center (baseView q n S K₁ ⊔ View.copy (reveal δ) permuted) - J.center (baseView q n S K₁)

#print axioms truncated_le_mixed
#print axioms full_le_truncated

#print axioms integrand
#print axioms increment
end OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Wing
