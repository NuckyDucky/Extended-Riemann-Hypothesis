import OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.Strip
import OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate.Convexity
import OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate.Copy.Cost
import OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate.CopyCost
import OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate.Triangle
import OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Labels

/-!
# Vertical transport of a finite price

The only isometric motions used below are complete lines of sites. Connecting
each site to a marked site gives a uniform bound for the whole motion. Joint
convexity then forces the price to be constant. Two charts that agree after
one vertical step therefore give the same reading at the starting sites.

The shared-bit calculation is adapted from OpenAI math (Apache-2.0),
revision 0a7d702ba75db81ba09de7600adeefcd637588c1, TensorRate/FlatLaw.lean
and Reflection/Mirror/MeanWidth.lean, specialized here to a single price.
-/

noncomputable section
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate
open OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror
open Filter Topology

namespace FieldTarget.AxisTranslation

variable {K X Y I : Type} [Field K]

private def asRates (p : Price K X) : Rates K X :=
  ⟨_, priceCorrespondence.rates p⟩

theorem eq_width [Finite I] (p : Price K X) (A : Finset X)
    (f : I → X) (hf : Set.range f = A) : wid p A = p.width f := by
  unfold wid
  apply le_antisymm <;> apply p.width_mono <;> simp [hf]

theorem image [DecidableEq X] (p : Price K X) (A : Finset Y) (f : Y → X) :
    wid p (A.image f) = wid (p.pull f) A := by
  rw [eq_width p _ (f ∘ (Subtype.val : A → Y)) (by simp [Set.range_comp])]
  unfold wid
  rw [Price.width_pull]

theorem mono (p : Price K X) : Monotone (wid p) := by
  intro A B h
  exact p.width_mono (by rintro _ ⟨x,rfl⟩; exact ⟨⟨_,h x.property⟩,rfl⟩)

attribute [local instance] labelCopyBound

variable [DecidableEq X]

theorem pair (p : Price K X) (x y : X) : wid p {x,y} = p.d x y := by
  rw [eq_width p _ (cond · x y) (by ext; simp [or_comm, eq_comm])]
  exact (placementRules.rules (asRates p)).width_pair _ _

theorem triple (p : Price K X) (x y z : X) :
    wid p {x,y,z} ≤ (p.d x y + p.d y z + p.d z x) / 2 := by
  rw [eq_width p _ ![x,y,z] (by ext; simp [eq_comm]; tauto),
    le_div_iff₀' (by norm_num : (0:ℝ) < 2)]
  exact triangleWidthLaw (asRates p) ![x,y,z]

theorem submod (p : Price K X) {A B : Finset X} (hn : (A ∩ B).Nonempty) :
    wid p (A ∪ B) + wid p (A ∩ B) ≤ wid p A + wid p B := by
  let i : ↥(A ∩ B : Finset X) → X := Subtype.val
  let a : A → X := Subtype.val
  let b : B → X := Subtype.val
  have := hn.to_subtype
  have := (hn.mono Finset.inter_subset_left).to_subtype
  let L := Layout.shared a (Fin 2)
  let t (j : Fin 2) (x : A → Fin 2) : K := if x = (fun _ => j) then 1 else 0
  have read (k) : Reads L t (i k) := by
    intro j ℓ x y hx hy h
    simp [t] at hx hy
    subst x; subst y
    exact h ⟨_,(Finset.mem_inter.mp k.property).1⟩ rfl
  let c := Sum.elim a b
  have stamp' : (stamp L t b).obj = (Raw.label K c (Fin 2)).obj := by
    symm
    rw [Raw.obj_eq]
    refine .inl ⟨Equiv.sumArrowEquivProdArrow .., fun _ _ _ h =>
      ⟨fun k => h (.inl k), fun k => h (.inr k)⟩, ?_⟩
    intro x
    simp only [Raw.label, stamp, Raw.of, shared_expansion, Finset.sum_apply]
    apply Finset.sum_congr rfl
    intro j _
    simp only [tmul_apply, t, ite_mul, one_mul, zero_mul, ← ite_and]
    simp [funext_iff]
  have h := (asRates p).copy_cost L t i b read

  have range : Set.range (Sum.elim i b) = B := by simp [i,b]; exact fun _ h => h.2
  rw [stamp', show ∑ j, t j = shared A (Fin 2) K from (shared_expansion ..).symm,
    bits_two, mul_one] at h
  change p.width c ≤ wid p A + (p.width (Sum.elim i b) - wid p (A ∩ B)) at h
  rw [← eq_width p _ _ range, ← eq_width p (A ∪ B) c (by simp [c,a,b])] at h
  linarith only [h]

theorem increment (p : Price K X) {A B : Finset X} (ha : A.Nonempty) (h : A ⊆ B) (x : X) :
    wid p (insert x B) - wid p B ≤ wid p (insert x A) - wid p A := by
  have hs : A ⊆ insert x A ∩ B := Finset.subset_inter (Finset.subset_insert _ _) h
  have hh := submod p (ha.mono hs)
  rw [Finset.insert_union, Finset.union_eq_right.mpr h] at hh
  linarith only [hh, mono p hs]

/-- A star with moving center controls one common bit, even when sites coincide. -/
theorem star (p : Price K X) (f : Y → X) (o : Y) (A : Finset Y) :
    wid p (insert (f o) (A.image f)) ≤ ∑ i ∈ A, p.d (f i) (f o) := by
  classical
  have zero : wid p {f o} = 0 := by
    have h := pair p (f o) (f o)
    rw [Finset.insert_eq_of_mem (Finset.mem_singleton_self _)] at h
    obtain ⟨_, _, _, _, r, g, hd, rfl⟩ := priceHull.hull p
    rw [h, Price.d_pull, hd, dist_self]
  induction A using Finset.induction_on with
  | empty => simp [zero]
  | @insert a A ha ih =>
    have h := increment p (Finset.singleton_nonempty (f o))
      (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self (f o) (A.image f))) (f a)
    rw [pair, zero] at h
    rw [Finset.sum_insert ha, Finset.image_insert, Finset.insert_comm (f o)]
    linarith only [ih, h]

omit [DecidableEq X] in
private theorem coin [Finite I] (p : Price K X) (f : I → X) :
    p (Obj.map f (Raw.label K id (Fin 2)).obj) = p.width f := by
  rw [← Raw.map_obj, Raw.map_label]
  rfl

/-- A bounded collection of complete unit-speed price lines transports a
shared binary label exactly. Each line may have its own direction. -/
theorem transport (p : Price K X) (A : Finset Y) (o : Y) (F : ℝ → Y → X)
    (r : Y → ℝ) (hr : ∀ t, ∀ x ∈ A, p.d (F t x) (F t o) ≤ r x)
    (hs : ∀ u v, ∀ x ∈ A, p.d (F u x) (F v x) = |u - v|)
    (a b : ℝ) : wid p (A.image (F a)) = wid p (A.image (F b)) := by
  let C := ∑ x ∈ A, r x
  have bound (t : ℝ) : wid p (A.image (F t)) ≤ C :=
    (mono p (Finset.subset_insert (F t o) _)).trans
      ((star p (F t) o A).trans (Finset.sum_le_sum (hr t)))
  let G (t : ℝ) (x : A) := F t x
  have rep (t : ℝ) : p (Obj.map (G t) (Raw.label K id (Fin 2)).obj) =
      wid p (A.image (F t)) := by
    rw [coin]
    exact (eq_width p _ (F t ∘ (Subtype.val : A → Y)) (by simp [Set.range_comp])).symm
  have order (u v : ℝ) : wid p (A.image (F v)) ≤ wid p (A.image (F u)) := by
    suffices wid p (A.image (F v)) ≤ (1 - (0:ℝ)) * wid p (A.image (F u)) + 0 * C by
      simpa using this
    apply ge_of_tendsto (show Tendsto (fun t : ℝ => (1 - t) * wid p (A.image (F u)) + t * C)
      (𝓝[>] 0) _ from Continuous.continuousWithinAt (by fun_prop))
    filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with t ht
    have ht0 := ht.1
    let w := u + (v - u) / t
    have hl : u - v = t * (u - w) := by unfold w; field_simp; ring
    have hh : v - w = (1 - t) * (u - w) := by unfold w; field_simp; ring
    have h := priceHull.joint p (Raw.label K (id : A → A) (Fin 2)).obj (G u) (G w) (G v)
      t ⟨ht0.le,ht.2⟩ (by
        intro x
        simp only [G, hs _ _ _ x.property, hl, abs_mul, abs_of_pos ht0, le_refl]) (by
        intro x
        simp only [G, hs _ _ _ x.property, hh, abs_mul, abs_of_nonneg (sub_nonneg.mpr ht.2), le_refl])
    rw [rep, rep, rep] at h
    exact h.trans (by gcongr; exact bound w)
  exact le_antisymm (order b a) (order a b)

variable {a b : ℝ}

/-- A complete vertical strip gives the same price after translation. -/
theorem slide (p : Price K X) (A : Finset Plane) (hA : (A : Set Plane) ⊆ vertical a b)
    (h0 : 0 ∈ A) (f : Plane → X)
    (hf : ∀ x ∈ vertical a b, ∀ y ∈ vertical a b, p.d (f x) (f y) = dist x y)
    (h : ℝ) : wid p (A.image f) = wid p (A.image (fun x => f (x + h • tip))) := by
  let F (t : ℝ) (x : Plane) := f (x + t • tip)
  have stays (t : ℝ) (x : Plane) (hx : x ∈ A) : x + t • tip ∈ vertical a b := by
    simpa [vertical] using hA hx
  have hr (t : ℝ) (x : Plane) (hx : x ∈ A) : p.d (F t x) (F t 0) ≤ dist x 0 := by
    unfold F
    rw [hf _ (stays t x hx) _ (stays t _ h0), dist_add_right]
  have hs (u v : ℝ) (x : Plane) (hx : x ∈ A) : p.d (F u x) (F v x) = |u - v| := by
    unfold F
    rw [hf _ (stays u x hx) _ (stays v x hx), dist_add_left, dist_eq_norm,
      ← sub_smul, norm_smul, norm_tip, mul_one, Real.norm_eq_abs]
  simpa only [F, zero_smul, add_zero] using transport p A 0 F (fun x => dist x 0) hr hs 0 h

/-- Agreeing on the upper page suffices. No price formula on the lower page
is assumed, even for a set with several reflected sites. -/
theorem across (p : Price K X) (A : Finset Plane) (hA : (A : Set Plane) ⊆ vertical a b)
    (h0 : 0 ∈ A) {f g : Plane → X}
    (hf : ∀ x ∈ vertical a b, ∀ y ∈ vertical a b, p.d (f x) (f y) = dist x y)
    (hg : ∀ x ∈ vertical a b, ∀ y ∈ vertical a b, p.d (g x) (g y) = dist x y)
    (agree : ∀ x ∈ vertical a b, 0 ≤ x 1 → f x = g x) :
    wid p (A.image f) = wid p (A.image g) := by
  let h := ∑ x ∈ A, |x 1|
  rw [slide p A hA h0 f hf h, slide p A hA h0 g hg h]
  congr 1
  apply Finset.image_congr
  intro x hx
  apply agree
  · simpa [vertical] using hA hx
  · have hx' : -x 1 ≤ h := (neg_le_abs _).trans
      (Finset.single_le_sum (f := fun y : Plane => |y 1|) (fun _ _ => abs_nonneg _) hx)
    simpa using neg_le_iff_add_nonneg'.mp hx'

end FieldTarget.AxisTranslation

#print axioms FieldTarget.AxisTranslation.star
#print axioms FieldTarget.AxisTranslation.transport
#print axioms FieldTarget.AxisTranslation.slide
#print axioms FieldTarget.AxisTranslation.across
