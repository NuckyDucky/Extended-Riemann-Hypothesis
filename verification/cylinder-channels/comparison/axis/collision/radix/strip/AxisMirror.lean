import AxisTranslation
import OAI.NumberTheory.ExtendedRiemannHypothesis.Angular.Width
import OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.Spec
import OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.Gain
import OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.Presentation
import OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.FitUnfoldProof
import OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.FitAddProof
import OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.CapacityContraction
import OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.CapacityVertical
import OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.TwistWire
import OAI.NumberTheory.ExtendedRiemannHypothesis.SpectralPrice.TensorPrice
import OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate.Entropy

/-!
# The mirror comparison from one measured plane

We use the price of the original plane throughout. The angular formula
gives its cone increments and vertical transport reads the two mixed
increments back on that same plane. The wire bound only needs controlled
vectors for this price. No extension of the plane formula to arbitrary
convex bodies is required.

Adapted from OpenAI math (Apache-2.0), commit
0a7d702ba75db81ba09de7600adeefcd637588c1, Reflection/Mirror/
CapacityCone, CapacityExchange, CapacityMain, TwistWire, Cross and Bound.
The exchange, capacity contradiction, wire estimates, and translation of
the limiting price to the mirror inequality are upstream arguments.
-/

noncomputable section

open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate
open OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror
open OAI.NumberTheory.ExtendedRiemannHypothesis (PlanePrice trivAV angular width_eq_angular View)
open Filter Topology MeasureTheory
open scoped RealInnerProductSpace

namespace FieldTarget.AxisMirror

/-- This is the one plane calibration we will actually have. -/
def Measured {K : Type} [Field K] (p : Price K Plane) : Prop :=
  ∀ A : Finset Plane, wid p A = Flat.width A

theorem calibrated {K : Type} [Field K] (J : PlanePrice (trivAV K)) (hn : ¬ NumberField K) :
    Measured (J.toTensorPrice hn) := by
  intro A
  let p := J.toTensorPrice hn
  rcases A.eq_empty_or_nonempty with rfl | h
  · let r : Rates K Plane := ⟨_, priceCorrespondence.rates p⟩
    have hz := r.width_empty (Subtype.val : (∅ : Finset Plane) → Plane)
    change r.width _ = _
    rw [hz]
    simp [Flat.width]
  have := h.to_subtype
  unfold wid
  rw [J.toTensorPrice_width]
  congr 1
  ext x
  simp

section Angular

private def support (A : Finset Plane) (h : A.Nonempty) (u : Plane) :=
  A.sup' h (fun x => ⟪u,x⟫)

/-- Read the marginal cost on the same angular measure as the final gain. -/
theorem width_inc {A : Finset Plane} (hA : A.Nonempty) (v : Plane) :
    Flat.width (insert v A) - Flat.width A =
    ∫ u, max (⟪u, v⟫ - support A hA u) 0 ∂angular := by
  have integral {B : Finset Plane} (h : B.Nonempty) :
      Integrable (fun u : Plane => B.sup' h (fun x => ⟪x,u⟫)) angular := by
    apply Continuous.integrable_angular
    exact Continuous.finset_sup'_apply _ fun _ _ => by fun_prop
  rw [width_eq_angular (Finset.insert_nonempty ..), width_eq_angular hA,
    ← integral_sub (integral (Finset.insert_nonempty ..)) (integral hA)]
  apply integral_congr_ae
  apply ae_of_all
  intro u
  have e : (fun x : Plane => ⟪x,u⟫) = fun x => ⟪u,x⟫ := funext fun _ => real_inner_comm ..
  dsimp only
  rw [Finset.sup'_insert hA, e, show ⟪v,u⟫ = ⟪u,v⟫ from real_inner_comm ..]
  change max ⟪u,v⟫ (support A hA u) - support A hA u = _
  rcases le_total ⟪u,v⟫ (support A hA u) with h | h
  · rw [max_eq_right h, sub_self, max_eq_right (sub_nonpos.mpr h)]
  · rw [max_eq_left h, max_eq_left (sub_nonneg.mpr h)]

lemma width_inc_eq {A : Finset Plane} (hA : A.Nonempty) (S : Finset Plane) (v : Plane)
    (h : ∀ u : Plane, support A hA u < ⟪u, v⟫ → ∀ x ∈ S, ⟪u, x⟫ ≤ support A hA u) :
    Flat.width (insert v A) - Flat.width A =
      Flat.width (insert v (A ∪ S)) - Flat.width (A ∪ S) := by
  have hB : (A ∪ S).Nonempty := hA.mono Finset.subset_union_left
  rw [width_inc hA, width_inc hB]
  apply integral_congr_ae
  apply ae_of_all
  intro u
  dsimp only
  have hle : support A hA u ≤ support _ hB u := by
    exact Finset.sup'_le hA _ fun x hx =>
      (A ∪ S).le_sup' (fun x => ⟪u, x⟫) (Finset.mem_union_left _ hx)
  rcases lt_or_ge (support A hA u) ⟪u, v⟫ with hlt | hge
  · have eq : support A hA u = support _ hB u := by
      apply hle.antisymm
      apply Finset.sup'_le hB
      intro x hx
      rcases Finset.mem_union.mp hx with hx | hx
      · exact A.le_sup' (fun x => ⟪u, x⟫) hx
      · exact h _ hlt _ hx
    rw [eq]
  · rw [max_eq_right (sub_nonpos.mpr hge), max_eq_right (sub_nonpos.mpr (hge.trans hle))]

lemma inner_plane (u v : Plane) : ⟪u, v⟫ = u 0 * v 0 + u 1 * v 1 := by
  simp [PiLp.inner_apply, Fin.sum_univ_two, mul_comm]

lemma cone {a u : Plane} {δ ε s : ℝ} (hδ : 0 < δ) (hs : |s| = 1)
    (hl : ⟪u, a⟫ < ⟪u, a + δ • !₂[s, ε]⟫)
    (hr : ⟪u, a + δ • !₂[2 * s, (0 : ℝ)]⟫ < ⟪u, a + δ • !₂[s, ε]⟫) :
    |u 0| < ε * u 1 := by
  rw [inner_add_right, real_inner_smul_right, lt_add_iff_pos_right] at hl
  rw [inner_add_right, real_inner_smul_right, inner_add_right, real_inner_smul_right,
    add_lt_add_iff_left, mul_lt_mul_iff_right₀ hδ] at hr
  replace hl := pos_of_mul_pos_right hl hδ.le
  simp [inner_plane] at hl hr
  rw [← mul_one |u 0|, ← hs, ← abs_mul, abs_lt]
  constructor <;> linarith

lemma dominate {S : Finset Plane} (hS : Controls S) (a : Plane) (ha : 0 < a 1) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ u : Plane, |u 0| < ε * u 1 → ∀ x ∈ S, ⟪u, x⟫ ≤ ⟪u, a⟫ := by
  obtain ⟨M, hM⟩ := (S.finite_toSet.image (fun x => |x 0 - a 0|)).bddAbove
  have hM' : 0 ≤ M := le_trans (abs_nonneg _) (hM ⟨0, hS.origin, rfl⟩)
  refine ⟨a 1 / (M + 1), by positivity, ?_⟩
  intro u hu x hx
  have hy : 0 < u 1 := pos_of_mul_pos_right ((abs_nonneg _).trans_lt hu) (by positivity)
  rw [div_mul_eq_mul_div, lt_div_iff₀ (by positivity)] at hu
  have h : u 0 * (x 0 - a 0) ≤ a 1 * u 1 :=
    calc
      _ ≤ |u 0 * (x 0 - a 0)| := le_abs_self _
      _ ≤ |u 0| * (M + 1) := by
        rw [abs_mul]
        gcongr
        exact (hM ⟨x, hx, rfl⟩).trans (le_add_of_nonneg_right zero_le_one)
      _ ≤ _ := hu.le
  rw [inner_plane, inner_plane]
  linear_combination h + u 1 * hS.lower x hx

/-- Cone increment equality on the pair `a,b`. -/
lemma cone_increment {S : Finset Plane} (hS : Controls S) (a : Plane) (ha : 0 < a 1) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ δ : ℝ, 0 < δ → ∀ s : ℝ, |s| = 1 →
      let b := a + δ • !₂[2 * s, 0]
      let c := a + δ • !₂[s, ε]
      Flat.width {c, a, b} - Flat.width {a, b} =
        Flat.width (insert c ({a, b} ∪ S)) - Flat.width ({a, b} ∪ S) := by
  obtain ⟨ε, hε, h⟩ := dominate hS a ha
  refine ⟨ε, hε, ?_⟩
  intro δ hδ s hs b c
  apply width_inc_eq (Finset.insert_nonempty ..)
  intro u hu x hx
  have hl (z : Plane) (hz : z ∈ ({a, b} : Finset Plane)) :
      ⟪u, z⟫ ≤ support {a, b} (Finset.insert_nonempty ..) u :=
    Finset.le_sup' (fun x => ⟪u, x⟫) hz
  have ha' := hl a (by simp)
  exact (h u (cone hδ hs (ha'.trans_lt hu) ((hl b (by simp)).trans_lt hu)) x hx).trans ha'

end Angular

section Exchange
open scoped unitInterval

variable {K X : Type} [Field K] [DecidableEq X]

/-- Marginal width. -/
def inc (p : Price K X) (z : X) (A : Finset X) := wid p (insert z A) - wid p A

variable {p : Price K X} {S : Finset X}

lemma diminish {A B : Finset X} {z : X} (ha : A.Nonempty) (h : A ⊆ B) :
    inc p z B ≤ inc p z A :=
  AxisTranslation.increment p ha h z

lemma exchange {a b c z : X} (h : inc p c {a, b} = inc p c ({a, b} ∪ S))
    (hf : inc p z ({a, b} ∪ S) ≤ 0) :
    inc p z {a, b} ≤ inc p z {a, c} := by
  have e : inc p c {a, b} ≤ inc p c {z, a, b} :=
    calc
      _ = _ := h
      _ ≤ inc p c (insert z ({a, b} ∪ S)) := sub_le_sub
        (AxisTranslation.mono p (Finset.insert_subset_insert _ (Finset.subset_insert _ _)))
        (sub_nonpos.mp hf)
      _ ≤ _ := diminish (Finset.insert_nonempty ..)
        (Finset.insert_subset_insert _ Finset.subset_union_left)
  calc
    _ ≤ inc p z {c, a, b} := by
      unfold inc at *
      rw [Finset.insert_comm c z] at e
      linarith only [e]
    _ ≤ inc p z {a, c} :=
      diminish (Finset.insert_nonempty ..) (by simp [Finset.insert_subset_iff])

variable [MetricSpace X] (hd : p.d = dist)
include hd

lemma inc_le (a c z : X) :
    inc p z {a, c} ≤ (dist z a - dist a c + dist c z) / 2 := by
  have h := AxisTranslation.triple p z a c
  rw [hd] at h
  rw [inc, AxisTranslation.pair, hd]
  linarith only [h]

lemma opposite {a b b' : X} (hb : dist b b' = dist a b + dist a b') (z : X) :
    dist z a ≤ inc p z {a, b} + inc p z {a, b'} := by
  let A : Finset X := {z, a, b}
  let A' : Finset X := {z, a, b'}
  have hcap : {z, a} ⊆ A ∩ A' := by simp [A, A', Finset.insert_subset_iff]
  have hcup : {b, b'} ⊆ A ∪ A' := by simp [A, A', Finset.insert_subset_iff]
  have h := (add_le_add (AxisTranslation.mono p hcup) (AxisTranslation.mono p hcap)).trans
    (AxisTranslation.submod p ((Finset.insert_nonempty ..).mono hcap))
  rw [AxisTranslation.pair, AxisTranslation.pair, hd, hb] at h
  rw [inc, inc, AxisTranslation.pair, AxisTranslation.pair, hd]
  dsimp only [A, A'] at h
  linarith only [h]

variable [CAT.Space X] {o : X} (hS : S.Nonempty) (ho : inc p o S ≤ 0)
include hS ho

lemma free (a b : X) (t : I) :
    inc p (CAT.chord a o t) ({a, b} ∪ S) ≤ 0 := by
  have hop : wid p (insert o ({a, b} ∪ S)) ≤ wid p ({a, b} ∪ S) :=
    sub_nonpos.mp ((diminish hS Finset.subset_union_right).trans ho)
  calc
    _ ≤ inc p (CAT.chord a o t) (insert o ({a, b} ∪ S)) := sub_le_sub
      (AxisTranslation.mono p (Finset.insert_subset_insert _ (Finset.subset_insert ..))) hop
    _ ≤ inc p (CAT.chord a o t) {a, o} :=
      diminish (Finset.insert_nonempty ..) (by simp [Finset.insert_subset_iff])
    _ ≤ 0 := (inc_le hd ..).trans (by
      rw [CAT.dist_chord_left, dist_comm o, CAT.dist_chord_right]
      exact le_of_eq (by ring))

lemma two_steps {a b b' c c' : X}
    (hb : dist b b' = dist a b + dist a b')
    (hc : dist a c = dist a c')
    (h : inc p c {a, b} = inc p c ({a, b} ∪ S))
    (h' : inc p c' {a, b'} = inc p c' ({a, b'} ∪ S)) :
    dist o a ^ 2 + dist o a ^ 2 ≤ dist o c ^ 2 + dist o c' ^ 2 := by
  -- Exchange puts a lower bound on the sum of distances to the chord.
  have lower (t : I) :
      dist c a ^ 2 + dist c' a ^ 2 ≤
      dist c (CAT.chord a o t) ^ 2 + dist c' (CAT.chord a o t) ^ 2 := by
    let z := CAT.chord a o t
    have lo : dist a c + dist a c' ≤ dist c z + dist c' z := by
      have i := (exchange h (free hd hS ho _ _ t)).trans (inc_le hd a c z)
      have j := (exchange h' (free hd hS ho _ _ t)).trans (inc_le hd a c' z)
      linear_combination 2 * i + 2 * j + 2 * opposite hd hb z
    rw [hc] at lo
    rw [dist_comm c a, dist_comm c' a, hc]
    linarith only [pow_le_pow_left₀ (by positivity) lo 2,
      sq_nonneg (dist c z - dist c' z)]
  -- Compare to CAT(0), divide by the chord parameter and let it go to zero.
  rw [dist_comm o a, dist_comm o c, dist_comm o c']
  suffices 2 * (1 - 0) * dist a o ^ 2 ≤ dist c o ^ 2 + dist c' o ^ 2 by
    linarith only [this]
  apply le_of_tendsto (show Tendsto (fun t => 2 * (1 - t) * dist a o ^ 2) (𝓝[>] 0) _
    from Continuous.continuousWithinAt (by fun_prop))
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with t ht
  let u : I := ⟨t, ht.1.le, ht.2⟩
  apply le_of_mul_le_mul_left _ ht.1
  have ht0 : 0 < t := ht.1
  linear_combination lower u + CAT.cn a o u c + CAT.cn a o u c'
    + t * sq_nonneg (dist c a) + t * sq_nonneg (dist c' a)

omit hS ho

/-- A point free over the controls must be at least unit distance from the tip. -/
theorem separation {A : Finset Plane} (hA : Controls A)
    {f : Plane → X} (hf : Isometry f)
    (e : ∀ V : Finset Plane, wid p (V.image f) = Flat.width V)
    (free : wid p (insert o (A.image f)) ≤ wid p (A.image f)) :
    1 ≤ dist o (f tip) := by
  apply Capacity.vertical hf
  intro a ha
  obtain ⟨ε, hε, cone⟩ := cone_increment hA a ha
  refine ⟨ε, hε, ?_⟩
  intro δ hδ
  let b (s : ℝ) := a + δ • !₂[2 * s, 0]
  let c (s : ℝ) := a + δ • !₂[s, ε]
  have eq (s : ℝ) (hs : |s| = 1) :
      inc p (f (c s)) {f a, f (b s)} = inc p (f (c s)) ({f a, f (b s)} ∪ A.image f) := by
    unfold inc
    simpa only [← e, Finset.image_insert, Finset.image_union, Finset.image_singleton]
      using cone δ hδ s hs
  refine two_steps hd ((show A.Nonempty from ⟨_, hA.origin⟩).image f) (sub_nonpos.mpr free)
    ?_ ?_ (eq 1 (by simp)) (eq (-1) (by simp))
  · simp only [hf.dist_eq, b, dist_add_left, dist_self_add_right]
    have opp : (!₂[2 * (-1), 0] : Plane) = -!₂[2 * 1, 0] := by
      ext i; fin_cases i <;> simp
    rw [opp, smul_neg, norm_neg, dist_eq_norm, sub_neg_eq_add, ← two_smul ℝ, norm_smul]
    norm_num [two_mul]
  · simp only [hf.dist_eq, dist_self_add_right, norm_smul]
    simp [EuclideanSpace.norm_eq, Fin.sum_univ_two]

end Exchange

lemma bound {K : Type} [Field K] {S : Finset Plane} (hS : Controls S)
    {p : Price K Plane} (hd : p.d = dist) (measured : Measured p)
    (q : Price K (Option Plane)) (hq : q.pull some = p)
    (hw : wid q (insert none (S.image some)) ≤ wid p S) :
    1 ≤ q.d none (some tip) := by
  classical
  obtain ⟨X, _, _, _, r, g, hrd, hg⟩ := priceHull.hull q
  have isom : Isometry (g ∘ some) := by
    refine Isometry.of_dist_eq (fun x y => ?_)
    dsimp only [Function.comp_apply]
    rw [← hrd, ← Price.d_pull, hg, ← Price.d_pull, hq, hd]
  rw [← hg, Price.d_pull, hrd]
  apply separation hrd hS isom
  · intro V
    rw [← Finset.image_image, AxisTranslation.image, hg, AxisTranslation.image, hq, measured V]
  rw [← Finset.image_image, ← Finset.image_insert, AxisTranslation.image, AxisTranslation.image, hg]
  exact hw.trans (by rw [AxisTranslation.image, hq])

/-- Lower bound of ERH `t:capacity`. -/
theorem controlledVectors {K : Type} [Field K] (hn : ¬ NumberField K)
    {S : Finset Plane} (hS : Controls S) (p : Price K Plane) (hd : p.d = dist)
    (measured : Measured p) (ε : ℝ) (hε : 0 < ε) (N : ℕ) :
  ∃ (m d : Type) (_ : Fintype m) (_ : Fintype d)
    (_ : Nonempty m) (_ : Nonempty d) (_ : N ≤ Fintype.card d) (v : m → d → K),
    Capacity.controlled S v ≠ 0 ∧ wid p S * bits m + (1 - ε) * bits d ≤
      p (Capacity.controlled S v) := by
  by_contra contra
  obtain ⟨q, hq, hw, ht⟩ := add_point hn hS p hd (1 - ε)
    (fun x y hx _ a b res => not_lt.mp fun gap => contra (Capacity.of_inconsistent hx res gap N))
  exact (sub_lt_self (1 : ℝ) hε).not_ge ((bound hS hd measured q hq hw).trans ht)

attribute [local instance] priceCorrespondence labelCopyBound

section Wire
open Twist
open scoped Classical

variable {K : Type} [Field K] [Finite K] {S : Finset Plane}

/-- Wire witness `t:wire`. -/
lemma wire_price (copy : CopyLaw)
    (hS : Controls S) (p : Price K Plane) (hp : p.d = dist)
    (measured : Measured p) (D : Type) [Finite D] [Nonempty D] :
    twistPrice p (spanWire K S D).obj = 2 * bits D := by
  have : Nonempty ↥S := ⟨⟨0, hS.origin⟩⟩
  have h := twistPrice_laws (S := S) p copy
  refine le_antisymm (wire_upper h hS hp D) ?_
  rcases (bits_nonneg D).eq_or_lt with hz | hD
  · rw [← hz, mul_zero]
    exact h.zero.ge.trans (h.res (.zero _))
  let r := twistPrice p (spanWire K S D).obj / bits D
  rw [← le_div_iff₀ hD]
  by_contra! hr : r < 2
  -- Choose epsilon so the controlled vector rate would exceed r/2,
  -- then sufficiently large dimension to absorb doubling and rounding.
  obtain ⟨ε, hε, hgap⟩ : ∃ ε : ℝ, 0 < ε ∧ 0 < 2 * (1 - ε) - r :=
    ⟨(2 - r) / 4, by linarith, by linarith⟩
  let bound := (1 + bits D) * r / (2 * (1 - ε) - r)
  obtain ⟨N, hN⟩ := exists_nat_gt ((2:ℝ) ^ bound)
  have hK : ¬ NumberField K := fun _ => not_finite K
  obtain ⟨I, X, _, _, _, _, hcard, v, hv, hc⟩ := controlledVectors hK hS p hp measured ε hε N
  have hX : (1 + bits D) * r < bits X * (2 * (1 - ε) - r) := by
    rw [← div_lt_iff₀ hgap, ← not_le, bits_le_iff, not_le]
    exact hN.trans_le (by exact_mod_cast hcard)
  have be : bits (X ⊕ X) = 1 + bits X := by
    rw [bits_eq, bits_eq, Fintype.card_sum, Nat.cast_add, ← two_mul,
      Real.logb_mul (by norm_num) (by positivity)]
    norm_num
  rw [← cv_eq_controlled] at hv hc
  have hwire : 2 * (p (cv S v) - wid p S * bits I) ≤ (1 + bits X + bits D) * r := by
    rw [← be]
    exact (wire_cv copy hS.tip_notMem p v hv).trans (wire_compare h D hD _)
  linarith only [hwire, hc, hX]

end Wire

section Mixed
open CAT
variable {T : ℝ} {K₀ K₁ S : Finset Plane}

variable {K : Type} [Field K]

/-- Mixed increment comparison in a CAT(0) price space with two pages. -/
private lemma mixed_le_of_isometry {X : Type} [MetricSpace X] [Space X] [DecidableEq X]
    (h : MirrorData T K₀ K₁ S) (p : Price K X) (hd : p.d = dist)
    {f g : Plane → X} (hf : Isometry f) (hg : Isometry g)
    (plane : ∀ A : Finset Plane, wid p (A.image f) = Flat.width A)
    (hag : ∀ x ∈ S, f x = g x) (htip : dist (f tip) (g tip) = 2) :
    mixed T K₀ K₁ + Flat.width K₁ ≤ wid p (insert (g revealSite) (K₁.image f)) := by
  have hT := h.one_le
  obtain ⟨a, b, ha, hb, ha', hb', hK⟩ := h.axis
  obtain ⟨chart, hd_chart, upper, lower⟩ :=
    strip_chart hf hg (by linarith : a < 0) (by linarith : 0 < b)
      (hag _ ha') (hag _ hb') htip

  -- Width calculations in the unfolded strip.
  have hD : axisSite T ∈ vertical a b := by
    change T - 1 ∈ Set.Icc _ _
    constructor <;> linarith
  have hr : reflected ∈ vertical a b := by
    change -1 ∈ Set.Icc _ _
    constructor <;> linarith
  have hB : ((insert reflected K₀ : Finset Plane) : Set Plane) ⊆ vertical a b := by
    rw [Finset.coe_insert]
    exact Set.insert_subset hr fun _ hx => hK _ hx
  have him : (insert reflected K₀).image chart =
      insert (g revealSite) (K₀.image f) := by
    rw [Finset.image_insert, lower _ hr (by simp [reflected]), reflY_reflected]
    rw [Finset.image_congr (show Set.EqOn chart f K₀ from
      fun _ hx => upper _ (hK _ hx) (h.upper _ hx))]

  have hflat (A : Finset Plane) (ha : (A : Set Plane) ⊆ vertical a b) (ho : 0 ∈ A) :
      wid p (A.image chart) = Flat.width A :=
    (AxisTranslation.across p A ha ho (f := chart) (g := f) (by rwa [hd])
      (by rw [hd]; exact fun x _ y _ => hf.dist_eq x y) upper).trans (plane A)
  have ho : 0 ∈ insert reflected K₀ := Finset.mem_insert_of_mem h.origin
  unfold mixed
  rw [← hflat _ hB ho, ← hflat (insert (axisSite T) (insert reflected K₀))
      (by rw [Finset.coe_insert]; exact Set.insert_subset hD hB) (Finset.mem_insert_of_mem ho),
    Finset.image_insert, him, upper _ hD (by simp [axisSite]),
    ← plane, Finset.image_insert]

  -- Submodularity across the two pages.
  let V := g revealSite
  let D := f (axisSite T)
  have hs : insert V (K₀.image f) ⊆ insert V (K₁.image f) :=
    Finset.insert_subset_insert _ (Finset.image_subset_image h.subset)
  have hm : wid p (insert D (K₁.image f)) ≤ wid p (insert D (insert V (K₁.image f))) :=
    AxisTranslation.mono p (Finset.insert_subset_insert _ (Finset.subset_insert _ _))
  linarith only [AxisTranslation.increment p (Finset.insert_nonempty _ _) hs D, hm]

/-- Mixed increment comparison on `Pages`. -/
theorem measured_mixed (h : MirrorData T K₀ K₁ S)
    (p : Price K Plane) (hd : p.d = dist) (measured : Measured p) (q : Price K (Pages S))
    (h₁ : q.pull (page1 S) = p) (h₂ : q.pull (page2 S) = p)
    (htip : q.d (page1 S tip) (page2 S tip) = 2) :
    mixed T K₀ K₁ + Flat.width K₁ ≤
      wid q (insert (page2 S revealSite) (K₁.image (page1 S))) := by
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

variable {K : Type} [Field K] [Finite K] {T : ℝ} {K₀ K₁ S : Finset Plane}

def sites (K₁ S : Finset Plane) : Option K₁ → Pages S :=
  Twist.double Subtype.val revealSite S

lemma not_number_field : ¬ NumberField K := fun _ => not_finite K

/-- The unfolding lower bound on the doubled diagonal (in bits). -/
lemma lower (h : MirrorData T K₀ K₁ S) (p : TensorPrice.Price K Plane) (hd : p.d = dist)
    (measured : Measured p) {t : Obj K (Pages S) → ℝ} (ht : Twist.Laws p t) :
    (mixed T K₀ K₁ + Flat.width K₁) * bits K ≤ t (Raw.label K (sites K₁ S) K).obj := by
  classical
  obtain ⟨r, h₁, h₂, htip, hprice⟩ := unfold_pages not_number_field h.controls p hd ht _
    (Raw.label_ne K (sites K₁ S) K)
  apply le_trans _ hprice
  have hr : Set.range (sites K₁ S) =
      (insert (page2 S revealSite) (K₁.image (page1 S)) : Finset (Pages S)) := by
    ext
    simp [Set.mem_range, sites, Twist.double, Option.exists, eq_comm]
  rw [r.label, ← AxisTranslation.eq_width r _ _ hr]
  exact mul_le_mul_of_nonneg_right (measured_mixed h p hd measured r h₁ h₂ htip) (bits_nonneg _)

end Double

lemma pos_log_q {q : ℕ} [Fact q.Prime] : 0 < Real.log q :=
  Real.log_pos (by exact_mod_cast (Fact.out : q.Prime).one_lt)

/-- The limit exists and is bounded below by the truncated angular integral,
for the normalized mirror cost `Cₙ / (n log q)`. -/
lemma mirror_limit {q : ℕ} [Fact q.Prime] (J : PlanePrice (trivAV (ZMod q)))
    {T : ℝ} {K₀ K₁ S : Finset Plane} (h : MirrorData T K₀ K₁ S) :
    ∃ z,
      (∫ P in {P : Plane | (0 < P 0 ∧ P 0 < P 1) ∧ P 1 ≤ T * P 0}, (P 1 - P 0) ∂angular)
        ≤ z ∧
      Tendsto (fun n =>
        (J.center (baseView q n S K₁ ⊔ View.copy revealSite permuted) -
         J.center (baseView q n S K₁)) / (n * Real.log q)) atTop (𝓝 z) := by
  have hk := h.subset h.origin
  have : Nonempty (↥K₁) := ⟨⟨0, hk⟩⟩
  have hb : revealSite ∉ S := fun hx => by
    have := h.lower _ hx
    norm_num [revealSite] at this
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

  refine ⟨t (Raw.label (ZMod q) (sites K₁ S) (ZMod q)).obj / bits (ZMod q) - Flat.width K₁,
    (truncated_le_mixed h).trans (le_sub_iff_add_le.mpr ?_), ?_⟩
  · exact (le_div_iff₀ (by rw [bq]; positivity)).mpr (lower h p hd measured ht)

  -- The limit formula for the twist gives exactly convergence of the revealed cost,
  -- after converting bits to nats and subtracting both independent diagonal prices.
  apply (((Twist.mirror_limit p entropyCopyLaw (Subtype.val : K₁ → Plane) _ hb (ZMod q)).div_const
    (bits (ZMod q))).sub_const (Flat.width K₁)).congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  let y := rawAfter q n S K₁ revealSite
  have pr : p y.obj = J.real y.lay y.val / Real.log 2 :=
    J.toTensorPrice_apply _ y.lay y.val
  change ((p y.obj - _) / _) / _ - _ = _
  rw [pr, center_after J h.shared hk, center_base J h.shared hk,
    measured S, bq, bits, Real.logb]
  field_simp
  ring

/-- Mirror bound from unfolding and twist. -/
theorem mirror : MirrorBound := by
  intro q _ J T K₀ K₁ S h
  obtain ⟨z, hz, ht⟩ := mirror_limit J h
  have hT : 0 < T := lt_of_lt_of_le zero_lt_one h.one_le
  have slack :=
    lt_of_lt_of_le (sub_lt_sub_left
      (div_lt_div_of_pos_right (by norm_num : (4 : ℝ) < 5) hT) _)
      ((full_le_truncated hT).trans hz)
  filter_upwards [eventually_gt_atTop (0 : ℕ), ht.eventually (le_mem_nhds slack)] with n hn hle
  rw [← mul_assoc]
  exact (le_div_iff₀' (mul_pos (by positivity) pos_log_q)).mp hle

end FieldTarget.AxisMirror

#print axioms FieldTarget.AxisMirror.calibrated
#print axioms FieldTarget.AxisMirror.width_inc
#print axioms FieldTarget.AxisMirror.controlledVectors
#print axioms FieldTarget.AxisMirror.wire_price
#print axioms FieldTarget.AxisMirror.measured_mixed
#print axioms FieldTarget.AxisMirror.mirror_limit
#print axioms FieldTarget.AxisMirror.mirror
