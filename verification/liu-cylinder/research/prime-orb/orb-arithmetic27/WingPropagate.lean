import WingCircuit
import OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Propagate.Band
import OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent.Psi
import OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Geometry.Tactic

/-! ## Propagate information through the revised input wall

Adapted from Resonance/Propagate.Engine, Resonance/Propagate.Potential, OpenAI math revision
0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.
All support and price tests use the same scale parameters.
-/
noncomputable section
set_option linter.concreteInstances false
set_option maxRecDepth 5000
set_option maxHeartbeats 950000
attribute [local irreducible] OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.count OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.W OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.extent


open OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Propagate

section
/-!
### The propagation induction

An interface `Propagator` capturing the three variants of the propagation
induction: tags, knowledge of lower coefficients, convex depth.

In our implementation the full pulse circuit computes a pair (leading, full).
For Peel we do not track the lower coefficients separately; rather we
propagate knowledge bounds directly on the residual “full minus leading term”.

The inductive invariant will be a predicate `Good i x U` for

* a degree `i`;
* a signal `x`, i.e., a scalar label function (e.g. into a ring of pairs);
* a region `U` of the momentum plane.

It asserts success in attaining the target throughout `U`. We aim to
establish it for every lane of every node on the corresponding band.
For knowledge and probe depth, the invariant requires an appropriate
derivation attaining the target *simultaneously* everywhere on `U`,
not merely separate derivations for each momentum.

For Tags, the invariant asks for passing on momenta of the compactification
that are approximated rigidly by `U`, roughly including "points at infinity
of `U`". In the interface itself we only use actual plane geometry.

Fix pulse parameters, a window (of momentum per degree), the view,
and the signal ring. To carry out propagation it suffices to provide
the data below. This is proved in `Propagator.propagate`.
-/

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Spread.Propagate

open OAI.NumberTheory.Transcendence.Tensor

variable {q : ℕ}

/-- The region of small support for a packet held on `K`. -/
def thin (p : Params q) (K : Cell) : Set Plane :=
  {P | K.support P ≤ p.B ^ 4}

/-- Large horizontal extent (of the controller's holding cell). -/
def Wide (p : Params q) (K : Cell) : Prop :=
  ∀ P : Plane, p.B ^ 6000 * |P 0| ≤ K.support P

variable {p : Params q}

lemma Wide.step {K : Cell} (hK : Wide p K) {w : Window p}
    {i h : ℕ} (hi : 0 < i)
    {X Y : Plane} (hP : X + Y ∈ w.band i (h + 1))
    (hX : X ∈ thin p K) : Y ∈ w.band i h :=
  w.step_controller hi hP ((hK X).trans hX)

variable {E : Type}

/-- The propagation invariant and the needed operations. -/
structure Propagator (w : Window p) (V : View Plane E) (R : Type) [CommRing R] where
  Good : ℕ → (E → R) → Set Plane → Prop
  subset {i x U W} : Good i x U → W ⊆ U → Good i x W
  union {i x U W} : Good i x U → Good i x W → Good i x (U ∪ W)
  zero {i U} : Good i 0 U
  sub {i x y U} : Good i x U → Good i y U → Good i (x - y) U
  /-- Outside `thin` we attain the target by support alone. -/
  wall {K : Cell} {x : E → R} {i h : ℕ} :
    V.center.HoldsOn K x → i ≤ p.k →
    Good i x (w.band i h ∩ (thin p K)ᶜ)

  /-- The heart of propagation. To attain the target for a product on some
  region, use the operands' estimates at their own bands. Require that,
  for decompositions of momentum where *both* operands have small support,
  each gets its momentum in its own band.

  Note we are restricting here to regions of form band ∩ thin;
  we needn't assume that the product is held on the corresponding cell `K`.
  We will actually apply this rule when a *packet* resulting from the product
  has `K` as its holding cell, helping us attain the target for that packet. -/
  mul {A B K : Cell} {x y : E → R} {i h : ℕ} :
    V.center.HoldsOn A x → V.center.HoldsOn B y →
    Good 1 x (w.band 1 h) → Good i y (w.band i h) →
    0 < i → i + 1 ≤ p.k →
    (∀ X Y : Plane, X + Y ∈ w.band (i + 1) (h + 1) ∩ thin p K →
      X ∈ thin p A → Y ∈ thin p B → X ∈ w.band 1 h ∧ Y ∈ w.band i h) →
    Good (i + 1) (x * y) (w.band (i + 1) (h + 1) ∩ thin p K)
  /-- Multiplication by a coefficient (0/1) held on the wide cell of
  the controller. -/
  bit {K : Cell} {z x : E → R} {i h : ℕ} :
    V.center.HoldsOn K z → Wide p K → (∀ e, z e = 0 ∨ z e = 1) →
    Good i x (w.band i h) → 0 < i → i ≤ p.k →
    Good i (z * x) (w.band i (h + 1))

namespace Propagator

variable {w : Window p} {V : View Plane E} {R : Type} [CommRing R]
  (T : Propagator w V R)
variable {i h : ℕ} {U : Set Plane}

lemma add {x y : E → R} (hx : T.Good i x U) (hy : T.Good i y U) :
    T.Good i (x + y) U := by
  simpa only [zero_sub, sub_neg_eq_add] using T.sub hx (T.sub T.zero hy)

lemma sum {ι : Type} (s : Finset ι) (x : ι → E → R)
    (h : ∀ a ∈ s, T.Good i (x a) U) : T.Good i (∑ a ∈ s, x a) U :=
  Finset.sum_induction x (fun y => T.Good i y U) (fun _ _ => T.add) T.zero h

/-- Propagate to a packet in a split if

* on the band, its thin region is disjoint from each other packet's thin region,
* on the intersection of the band with its thin region we have attained
  the target for the whole (the sum).

The packet recovers the target on the part where it didn't have enough
support, by subtracting all the *other* packets (which there have
plenty of support) from the sum.
-/
lemma split {ι : Type} [Fintype ι] {x : ι → E → R}
    (K : ι → Cell) (hc : ∀ a, V.center.HoldsOn (K a) (x a))
    (hik : i ≤ p.k)
    (hd : ∀ P ∈ w.band i h, ∀ a b, P ∈ thin p (K a) → P ∈ thin p (K b) → a = b)
    (a : ι)
    (hx : T.Good i (∑ b, x b) (w.band i h ∩ thin p (K a))) :
    T.Good i (x a) (w.band i h) := by
  classical
  suffices hh : T.Good i (x a) (w.band i h ∩ thin p (K a)) by
    simpa only [← Set.inter_union_distrib_left, Set.union_compl_self, Set.inter_univ]
      using T.union hh (T.wall (h := h) (hc a) hik)
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a)] at hx
  rw [← add_sub_cancel_right (x a) (∑ b ∈ Finset.univ.erase a, x b)]
  refine T.sub hx (T.sum _ _ fun b hb => ?_)
  exact T.subset (T.wall (h := h) (hc b) hik) fun P hP =>
    ⟨hP.1, fun hbad => (Finset.mem_erase.mp hb).1 (hd P hP.1 b a hbad hP.2)⟩

/-- Permutation step by sum of products with controller entries. -/
lemma perm {n : ℕ} {x : Sig n E R} {π : E → Equiv.Perm (Fin n)} {K : Cell}
    (hc : V.center.HoldsOn K π) (hw : Wide p K)
    (hi : 0 < i) (hik : i ≤ p.k)
    (hx : ∀ j, T.Good i (x j) (w.band i h)) :
    ∀ j, T.Good i (scramble π x j) (w.band i (h + 1)) := by
  intro j
  rw [scramble_apply_eq_sum]
  refine T.sum _ _ fun l _ => T.bit ?_ hw ?_ (hx l) hi hik
  · exact hc.map (fun π' => if l = π'.symm j then 1 else 0)
  · intro e
    simp only [permEntry]
    split
    · exact Or.inr rfl
    · exact Or.inl rfl

end Propagator
end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Spread.Propagate

/-!
## Shared propagation induction

The pulse geometry ensures that the operations supplied by a
`Propagator` suffice to attain the targets at the bands of
*all* derived nodes of degree up to `k`, assuming attainment
at the input.

Proved once here for the three variants of (t:prop).
-/

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Spread.Propagate
open OAI.NumberTheory.Transcendence.Tensor

variable {q : ℕ} {p : Params q} {E : Type} {V : View Plane E}
  {R : Type} [CommRing R] {w : Window p}

/-- For a product split, the operand bands suffice at the retained packet.
The small wall bounds force both factors to receive the correct
horizontal fractions. -/
private lemma retained_step (W : Walls p)
    {i j l : p.Bin} {d h : ℕ}
    (hr : i.Retain j l (d + 1)) (hd : 0 < d) (hdk : d + 1 ≤ p.k)
    (X Y : Plane) (hp : X + Y ∈ w.band (d + 1) (h + 1) ∩ thin p (W.poly l))
    (hX : X ∈ thin p (W.poly i)) (hY : Y ∈ thin p (W.poly j)) :
    X ∈ w.band 1 h ∧ Y ∈ w.band d h := by
  -- Output momentum is in the open sector for l, a regular bin.
  obtain ⟨hpos, hs⟩ := hr.regW.sector
    ((W.wall l).sector (w.eta_le (Nat.succ_pos _) hp.1) hp.2)
  have hB : (X + Y) 0 ≤ p.B ^ 2 := by
    rw [sq]
    exact ((div_le_iff₀ (by positivity)).mp (w.div_le hp.1)).trans
      (mul_le_mul p.q_le ((Nat.cast_le.mpr hdk).trans p.k_le) (by positivity) p.B_pos.le)
  obtain ⟨hx, hy⟩ := hr.pin hd (W.wall i) (W.wall j) hX hY rfl hpos hB hs
  exact ⟨w.backstep hp.1 (by simpa using hx), w.backstep hp.1 hy⟩

namespace Propagator

variable (T : Propagator w V R) {n : ℕ} {s : Setup p V n R}
  {d h : ℕ}

private lemma gap {x u a : Sig n E R}
    (sp : Gap p V x u a) (hd : 0 < d) (hdk : d ≤ p.k) (r : Fin n)
    (hx : T.Good d (x r) (w.band d h)) :
    T.Good d (u r) (w.band d h) := by
  refine T.split (x := fun b => cond b (u r) (a r))
    (fun b => cond b p.Kup p.Kdown) ?_ hdk ?_ true ?_
  · rintro (_|_)
    · exact sp.held_down r
    · exact sp.held_up r
  · intro P hp
    have hne (hu : P ∈ thin p p.Kup) (hdn : P ∈ thin p p.Kdown) : False :=
      (p.gap_unique (w.eta_le hd hp)).elim (fun h => h.not_ge hu) (fun h => h.not_ge hdn)
    rintro (_|_) (_|_) hi hj
    exacts [rfl, (hne hj hi).elim, (hne hi hj).elim, rfl]
  · rw [Fintype.sum_bool]
    rw [← sp.add_eq] at hx
    exact T.subset hx Set.inter_subset_left

private lemma fan {z : p.Bin → Sig n E R} (W : Walls p)
    (held : ∀ i, Held V (p.Kcom ⊔ W.poly i) (z i))
    (hd : 0 < d) (hdk : d ≤ p.k) (i : p.Bin) (r : Fin n)
    (hx : T.Good d ((∑ j, z j) r) (w.band d h ∩ thin p (W.poly i))) :
    T.Good d (z i r) (w.band d h) := by
  rw [Finset.sum_apply] at hx
  exact T.split W.poly (fun j => (held j).mono le_sup_right r) hdk
    (fun _ hp i j => (W.wall i).unique (W.wall j) (w.eta_le hd hp)) i hx

/-- If we meet the target for the input, we meet it at all derived signals,
on their respective bands, up to degree `k`. -/
theorem propagate {x : Sig n E R} (hx : Derived s d h x) (hdk : d ≤ p.k)
    (hY : ∀ r, T.Good 1 (s.Y r) (w.band 1 0)) :
    ∀ r, T.Good d (x r) (w.band d h) := by
  induction hx with
  | input => exact hY
  | mono _ le ih => exact fun r => T.subset (ih hdk r) (w.band_antitone le)
  | zero => exact fun _ => T.zero
  | sub _ _ ix iy => exact fun r => T.sub (ix hdk r) (iy hdk r)
  | perm dx hπ ih => exact T.perm hπ p.S_horizontal dx.pos hdk (ih hdk)
  | gap dx sp ih => exact fun r => T.gap sp dx.pos hdk r (ih hdk r)
  | fan dz held i ih =>
    intro r
    apply T.fan s.walls held dz.pos hdk
    exact T.subset (ih hdk r) Set.inter_subset_left
  | filtered _ dy hx hy sum held retain ix iy =>
    intro r
    -- Needn't attain the unsplit product on the whole band;
    -- only inside the thin region of this retained packet.
    apply T.fan s.walls held (Nat.succ_pos _) hdk
    rw [sum, Pi.mul_apply]
    exact T.mul (hx.mono le_sup_right r) (hy.mono le_sup_right r)
      (ix p.k_pos r) (iy (Nat.le_of_succ_le hdk) r) dy.pos hdk
      (retained_step s.walls retain dy.pos hdk)

end Propagator
end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Spread.Propagate

/-!
## Target-depth indicators

A convenient way to request a depth bound `f` on `U` is by the target
`U.indicator f`: outside `U` this only asks for depth zero.

Both Peel and Probe use depth rules formulated to allow targets of
such crude form. We collect a few estimates used for both.
-/

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Spread.Propagate

open Set OAI.NumberTheory.Transcendence.Tensor
variable {U W : Set Plane} {f : Plane → ℝ} {P : Plane}

lemma indicator_union_le (P : Plane) :
    (U ∪ W).indicator f P ≤ max (U.indicator f P) (W.indicator f P) := by
  by_cases hp : P ∈ U ∪ W
  · rw [indicator_of_mem hp]
    rcases hp with hp | hp
    · rw [indicator_of_mem hp]
      exact le_max_left ..
    · rw [indicator_of_mem hp]
      exact le_max_right ..
  · rw [indicator_of_notMem hp,
      indicator_of_notMem (show P ∉ U from fun h => hp (.inl h))]
    exact le_max_left ..

variable {q : ℕ} {p : Params q}

lemma indicator_wall {K : Cell} (hf : ∀ P ∈ U, f P ≤ p.B ^ 4) (P : Plane) :
    (U ∩ (thin p K)ᶜ).indicator f P ≤ K.support P :=
  indicator_apply_le' (fun hp => (hf _ hp.1).trans (le_of_not_ge hp.2))
    (fun _ => K.support_nonneg_apply _)

/-- Reaching a target by a sum of depths need only be checked
where both depths are small. -/
lemma via_small (p : Params q) {x y : ℝ}
    (hf : P ∈ U → f P ≤ p.B ^ 4) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : P ∈ U → x ≤ p.B ^ 4 → y ≤ p.B ^ 4 → f P ≤ x + y) :
    U.indicator f P ≤ x + y := by
  refine indicator_apply_le' (fun hp => ?_) (fun _ => add_nonneg hx hy)
  rcases le_total (p.B ^ 4) x with h1 | h1
  · exact (hf hp).trans (h1.trans (le_add_of_nonneg_right hy))
  rcases le_total (p.B ^ 4) y with h2 | h2
  · exact (hf hp).trans (h2.trans (le_add_of_nonneg_left hx))
  exact h hp h1 h2

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Spread.Propagate
end

section
/-!
### Convex potential and probe windows

`potential i` is the target of probe-depth propagation at degree `i`,
as in (t:depth). The target is only on the band (the band of a window
chosen for depth propagation here) where the normalized horizontal
momentum is in a trimmed subinterval of [1,q].

This file sets up the target and proves the numerical properties used
to propagate depth through multiplication, permutations, etc.
-/

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Spread.Propagate

open OAI.NumberTheory.Transcendence.Tensor

variable {q : ℕ} (p : Params q)

/-- Use this window for depth propagation. -/
def depthWindow : Window p where
  left := 1 + p.eta / 4
  right := q - p.eta / 4
  left_bound := by pulse_bound p
  right_bound := sub_le_self _ (by have := p.eta_pos; positivity)

/-- Band after trimming contains [1+η/2, q-η/2] at the heights reached. -/
lemma depthWindow_trims {h : ℕ} (hh : h ≤ 4 * p.k) :
    Set.Icc (1 + p.eta / 2) (q - p.eta / 2) ⊆ (depthWindow p).trims h := by
  have hloss : h * (p.B ^ 8)⁻¹ ≤ p.eta / 4 := by pulse_bound p [hh]
  simp only [Window.trims, depthWindow]
  apply Set.Icc_subset_Icc <;> linarith

/-- Target before restricting to a band. -/
def potential (i : ℕ) (P : Plane) : ℝ :=
  p.c * i * p.psi (P 0 / i)

lemma potential_le {i h : ℕ} (hi : i ≤ p.k)
    {P : Plane} (hP : P ∈ (depthWindow p).band i h) :
    potential p i P ≤ p.B ^ 4 := by
  have hc := p.c_pos
  calc
    _ ≤ p.c * i * q := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      refine (p.psi_upper ?_).trans ((depthWindow p).div_le hP)
      apply le_trans _ ((depthWindow p).band_bounds hP).1
      exact p.eta_pos.le.trans (depthWindow p).left_bound
    _ ≤ _ := by pulse_bound p [hi]

/-- Jensen with degree weights `1,i`. -/
lemma potential_succ (X Y : Plane) {i : ℕ} (hi : 0 < i) :
    potential p (i + 1) (X + Y) ≤ potential p 1 X + potential p i Y := by
  have hi' : 0 < (i : ℝ) := by positivity
  have h := p.psi_convex.2 (Set.mem_univ (X 0)) (Set.mem_univ (Y 0 / i))
    (show 0 ≤ 1 / ((i : ℝ) + 1) by positivity)
    (show 0 ≤ i / ((i : ℝ) + 1) by positivity) (by field_simp; ring)
  simp only [smul_eq_mul] at h
  rw [show 1 / (i + 1) * X 0 + i / (i + 1) * (Y 0 / i) = (X 0 + Y 0) / (i + 1) by
    field_simp] at h
  simp only [potential, Nat.cast_add, Nat.cast_one, mul_one, div_one]
  refine (mul_le_mul_of_nonneg_left h
    (show 0 ≤ p.c * (i + 1) from mul_nonneg p.c_pos.le (by positivity))).trans ?_
  exact le_of_eq (by field_simp)

/-- The support of the controller can pay for the change of a
Lipschitz target in a momentum decomposition. -/
lemma lipschitz_shift {g : ℝ → ℝ} (hg : ∀ t u, g t - g u ≤ p.B ^ 4 * |t - u|)
    {K : Cell} (hw : Wide p K) (X Y : Plane) {d : ℝ} (hd : 0 < d) :
    p.c * d * g ((X + Y) 0 / d) ≤ K.support X + p.c * d * g (Y 0 / d) := by
  rw [← sub_le_iff_le_add, ← mul_sub]
  refine (mul_le_mul_of_nonneg_left (hg _ _) (mul_nonneg p.c_pos.le hd.le)).trans ?_
  rw [← sub_div, show (X + Y) 0 - Y 0 = X 0 from add_sub_cancel_right _ _,
    abs_div, abs_of_pos hd]
  calc
    _ = p.c * p.B ^ 4 * |X 0| := by field_simp
    _ ≤ _ := (mul_le_mul_of_nonneg_right (by pulse_bound p) (abs_nonneg _)).trans (hw X)

lemma potential_shift {K : Cell} (hw : Wide p K) (X Y : Plane) {i : ℕ} (hi : 0 < i) :
    potential p i (X + Y) ≤ K.support X + potential p i Y := by
  refine lipschitz_shift p ?_ hw X Y (by positivity)
  intro t u
  have h := p.psi_lipschitz.dist_le_mul t u
  rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one] at h
  exact ((le_abs_self _).trans h).trans
    (mul_le_mul_of_nonneg_right (by pulse_bound p) (abs_nonneg _))

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Spread.Propagate
end

#print axioms OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Spread.Propagate.Propagator.propagate
#print axioms OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Spread.Propagate.via_small
