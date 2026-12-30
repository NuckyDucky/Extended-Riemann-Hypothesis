import WingGeometry
import OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Sig
import OAI.NumberTheory.ExtendedRiemannHypothesis.Label.Holds
import OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Digit.Defs
import OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Birth.Defs

/-! ## The pulse circuit on the narrower input cell

Adapted from Resonance/Circuit, Resonance/CircuitOps, Resonance/CircuitMap, Resonance/Derived, Resonance/Construct.Spec, OpenAI math revision
0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.
Specialized setup and all maps use the moving input corner. The original propagation geometry is shared.
-/
noncomputable section
set_option linter.concreteInstances false
set_option maxRecDepth 5000
set_option maxHeartbeats 950000
attribute [local irreducible] OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.count OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.W OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.extent


section
/-!
### Pulse certificates

An exact account of one finished vector computation. Records signal
values, holdings and exact identities *after* all extensions to realize
integer splits. No size, price or asymptotics here.

Paper: "The circuit" in "A filtered power of one signal". We describe
it for signals with values in any commutative ring; in particular:

* 𝓞 K × 𝓞 K: run full-value and leading-coefficient computations
  in parallel, rather than computing all coefficients (the difference
  tracks lower coefficients);
* ZMod q: for saturation, just leading signals reduced.

`Fork` is the multiplication stage up through (t:rawsum), whose two
branches split input factors and products by angular sectors. We split
even products for rejected pairs (not required, same bounds). `Run`
iterates such stages, gap-splitting and taking the up component.
`Pulse` ends without splitting after the last multiplication. This is
the interface supplied by the integer construction; the final `Fork`
is separately available to pass geometric data to the high seed.
-/

open OAI.NumberTheory.Transcendence.Tensor (Plane)

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Spread

variable {q n : ℕ} {p : Params q} {E : Type} {V : View Plane E} {R : Type}

/-- Lane vector held on the specified cell. -/
def Held (V : View Plane E) (U : Cell) (x : Sig n E R) : Prop :=
  ∀ l, V.center.HoldsOn U (x l)

/-- The setup for one pulse: geometry, controller, and input signal. -/
structure Setup (p : Params q) (V : View Plane E) (n : ℕ) (R : Type) where
  walls : Walls p
  ctrl : E → Equiv.Perm (Fin n)
  Y : Sig n E R
  hctrl : V.center.HoldsOn p.S ctrl
  hY : Held V p.inputCell Y

/-- Permuted input, before the gap split. -/
def Setup.b (s : Setup p V n R) : Sig n E R :=
  scramble s.ctrl s.Y

/-- All packets in a filtered product branch. -/
structure Branch (p : Params q) (n : ℕ) (E R : Type) where
  x : p.Bin → Sig n E R
  y : p.Bin → Sig n E R
  w : p.Bin → p.Bin → p.Bin → Sig n E R

/-- Data in a multiplication stage (before gap split). -/
structure Fork (p : Params q) (n : ℕ) (E R : Type) where
  fst : Branch p n E R
  snd : Branch p n E R

variable [CommRing R]

open scoped Classical in
/-- Bins retained at degree `d` after multiplying bins `i` and `j`. -/
def retained (d : ℕ) (i j : p.Bin) : Finset p.Bin :=
  {l | i.Retain j l d}

@[simp]
theorem mem_retained {d : ℕ} {i j l : p.Bin} :
    l ∈ retained d i j ↔ i.Retain j l d := by
  classical
  simp [retained]

/-- Branch sum over retained packets at degree `d`. -/
def Branch.out (g : Branch p n E R) (d : ℕ) : Sig n E R :=
  ∑ i, ∑ j, ∑ l ∈ retained d i j, g.w i j l

/-- Raw output at degree `d`. -/
def Fork.raw (f : Fork p n E R) (ctrl : E → Equiv.Perm (Fin n)) (d : ℕ) :
    Sig n E R :=
  scramble ctrl (f.fst.out d) - f.snd.out d

/-- Exact circuit equations for a branch with inputs `X` held on
`U` and `Y` held on `p.Kup`. -/
structure Branch.Valid (g : Branch p n E R) (V : View Plane E) (W : Walls p)
    (U : Cell) (X Y : Sig n E R) : Prop where
  sum_x : ∑ i, g.x i = X
  sum_y : ∑ j, g.y j = Y
  sum_w (i j) : ∑ l, g.w i j l = g.x i * g.y j
  held_x (i) : Held V (U ⊔ W.poly i) (g.x i)
  held_y (j) : Held V (p.Kup ⊔ W.poly j) (g.y j)
  held_w (i j l) : Held V (p.Kcom ⊔ W.poly l) (g.w i j l)

/-- Exact circuit equations for the two branches in (t:two-products),
with lower packet `a` and previous vector `v`. -/
structure Fork.Valid (f : Fork p n E R) (s : Setup p V n R)
    (a v : Sig n E R) : Prop where
  fst : f.fst.Valid V s.walls p.inputCell s.Y (scramble s.ctrl⁻¹ v)
  snd : f.snd.Valid V s.walls p.Kdown a v

/-- Gap split of `x` into upper and lower signals. -/
structure Gap (p : Params q) (V : View Plane E) (x u a : Sig n E R) : Prop where
  add_eq : u + a = x
  held_up : Held V p.Kup u
  held_down : Held V p.Kdown a

/-- Reaching a vector at a given degree by iterating multiplication
stages with gap splits. Parameters `u`, `a` record initial gap split. -/
inductive Run (s : Setup p V n R) (u a : Sig n E R) : ℕ → Sig n E R → Prop
| start (split : Gap p V s.b u a) : Run s u a 1 u
| step {d : ℕ} {v v' a' : Sig n E R} {f : Fork p n E R}
    (prev : Run s u a d v) (valid : f.Valid s a v)
    (split : Gap p V (f.raw s.ctrl (d + 1)) v' a') :
    Run s u a (d + 1) v'

/-- `f` is a final multiplication after a run of length `k - 1`. -/
def Fork.Final (f : Fork p n E R) (s : Setup p V n R) : Prop :=
  ∃ u a v, Run s u a (p.k - 1) v ∧ f.Valid s a v

/-- Output of a pulse: the raw output of the final multiplication. -/
def Pulse (s : Setup p V n R) (o : Sig n E R) : Prop :=
  ∃ f : Fork p n E R, f.Final s ∧ f.raw s.ctrl p.k = o

/-- Main-node closure for propagation.

`Derived s d h x` means `x` has a derivation from the input at
degree `d` and height ≤ `h`, using steps preserving the estimates
of (t:prop). Here only permutations and filtered products count
towards height (no band loss is needed at linear operations and splits).

All derived vectors are held on the common cell. -/
inductive Derived (s : Setup p V n R) : ℕ → ℕ → Sig n E R → Prop
| input : Derived s 1 0 s.Y
| mono {d h h' x} (dx : Derived s d h x) (le : h ≤ h') : Derived s d h' x
| zero {d h} (hd : 0 < d) : Derived s d h 0
| sub {d h x y} (dx : Derived s d h x) (dy : Derived s d h y) :
    Derived s d h (x - y)
| perm {d h x π} (dx : Derived s d h x) (hπ : V.center.HoldsOn p.S π) :
    Derived s d (h + 1) (scramble π x)
| gap {d h x u a} (dx : Derived s d h x) (split : Gap p V x u a) :
    Derived s d h u
| fan {d h} {z : p.Bin → Sig n E R} (dz : Derived s d h (∑ i, z i))
    (held : ∀ i, Held V (p.Kcom ⊔ s.walls.poly i) (z i))
    (i : p.Bin) :
    Derived s d h (z i)
| filtered {d h x y} {z : p.Bin → Sig n E R} {i j l : p.Bin}
    (dx : Derived s 1 h x) (dy : Derived s d h y)
    (hx : Held V (p.Kcom ⊔ s.walls.poly i) x)
    (hy : Held V (p.Kcom ⊔ s.walls.poly j) y)
    (sum : ∑ l, z l = x * y)
    (held : ∀ l, Held V (p.Kcom ⊔ s.walls.poly l) (z l))
    (retain : i.Retain j l (d + 1)) :
    Derived s (d + 1) (h + 1) (z l)

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Spread
end

section
/-!
### Holdings of pulse vectors
-/

open OAI.NumberTheory.Transcendence.Tensor (Plane)

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Spread

variable {q n : ℕ} {p : Params q} {E : Type} {V : View Plane E} {R : Type}
variable {U : Cell} {x y : Sig n E R}

theorem Held.mono (hx : Held V U x) {W : Cell} (h : W ≤ U) :
    Held V W x :=
  fun i z hz ↦ hx i z (h hz)

theorem Held.mono_view (hx : Held V U x) {V' : View Plane E} (h : V.center ≤ V'.center) :
    Held V' U x :=
  fun i ↦ (hx i).mono h

theorem Held.postcomp (hx : Held V U x) {S : Type} (f : R → S) :
    Held V U (fun i e ↦ f (x i e)) :=
  fun i ↦ (hx i).map f

theorem Held.scramble (hx : Held V U x) {π : E → Equiv.Perm (Fin n)}
    (hπ : V.center.HoldsOn U π) :
    Held V U (scramble π x) :=
  fun i ↦ hπ.map₂ (.pi hx) (fun σ y ↦ y (σ.symm i))

variable [CommRing R]

theorem Held.zero : Held V U (0 : Sig n E R) :=
  fun _ _ _ ↦ V.center.holds_const _ _

theorem Held.add (hx : Held V U x) (hy : Held V U y) : Held V U (x + y) :=
  fun i ↦ (hx i).map₂ (hy i) (· + ·)

theorem Held.sub (hx : Held V U x) (hy : Held V U y) : Held V U (x - y) :=
  fun i ↦ (hx i).map₂ (hy i) (· - ·)

theorem Held.mul (hx : Held V U x) (hy : Held V U y) : Held V U (x * y) :=
  fun i ↦ (hx i).map₂ (hy i) (· * ·)

theorem Held.sigMap (hx : Held V U x) {S : Type} [CommRing S] (φ : R →+* S) :
    Held V U (sigMap φ x) :=
  hx.postcomp φ

theorem Held.lead {x : Sig n E (R × R)} (hx : Held V U x) :
    Held V U (lead x) :=
  hx.postcomp Prod.fst

theorem Held.full {x : Sig n E (R × R)} (hx : Held V U x) :
    Held V U (full x) :=
  hx.postcomp Prod.snd

theorem Held.sum {I : Type} {t : Finset I} {z : I → Sig n E R}
    (hz : ∀ i ∈ t, Held V U (z i)) :
    Held V U (∑ i ∈ t, z i) :=
  Finset.sum_induction _ _ (fun _ _ ↦ Held.add) .zero hz

omit [CommRing R] in
theorem Setup.hctrl_inv (s : Setup p V n R) : V.center.HoldsOn p.S (s.ctrl⁻¹) :=
  s.hctrl.map (·⁻¹)

omit [CommRing R] in
theorem Setup.hctrl_com (s : Setup p V n R) : V.center.HoldsOn p.Kcom s.ctrl :=
  fun z hz ↦ s.hctrl z (p.Kcom_le_S hz)

omit [CommRing R] in
theorem Setup.held_b (s : Setup p V n R) : Held V p.Kcom s.b :=
  (s.hY.mono p.Kcom_le_inputCell).scramble s.hctrl_com

theorem Branch.Valid.held_out {g : Branch p n E R} {W X Y}
    (hg : g.Valid V W U X Y) (d : ℕ) :
    Held V p.Kcom (g.out d) := by
  unfold Branch.out
  exact .sum fun i _ ↦ .sum fun j _ ↦ .sum fun l _ ↦ (hg.held_w i j l).mono le_sup_left

variable {s : Setup p V n R} {u a v : Sig n E R} {d : ℕ}

theorem Fork.Valid.held_raw {f : Fork p n E R} (hf : f.Valid s a v) (d : ℕ) :
    Held V p.Kcom (f.raw s.ctrl d) :=
  ((hf.fst.held_out d).scramble s.hctrl_com).sub (hf.snd.held_out d)

theorem Run.initial (hr : Run s u a d v) : Gap p V s.b u a := by
  induction hr with
  | start sp => exact sp
  | step _ _ _ ih => exact ih

theorem Run.held (hr : Run s u a d v) : Held V p.Kup v := by
  cases hr with
  | start sp => exact sp.held_up
  | step _ _ sp => exact sp.held_up

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Spread
end

section
/-!
### Changing signal ring

A ring homomorphism can be applied pointwise to a pulse certificate.
Simultaneously we allow passing to a more informative view. This is
used when passing from an integer pulse to the leading signals in a
residue field after low residue copies.
-/

open OAI.NumberTheory.Transcendence.Tensor (Plane)

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Spread

variable {q n : ℕ} {p : Params q} {E : Type} {V : View Plane E} {R : Type}
variable [CommRing R] {S : Type} [CommRing S] {V' : View Plane E}
variable (φ : R →+* S) (hv : V.center ≤ V'.center)

/-- Setup after applying a ring map in a more informative view. -/
def Setup.map (s : Setup p V n R) : Setup p V' n S where
  walls := s.walls
  ctrl := s.ctrl
  Y := sigMap φ s.Y
  hctrl := s.hctrl.mono hv
  hY := (s.hY.sigMap φ).mono_view hv

/-- Pointwise image of a branch. -/
def Branch.map (g : Branch p n E R) : Branch p n E S where
  x i := sigMap φ (g.x i)
  y j := sigMap φ (g.y j)
  w i j l := sigMap φ (g.w i j l)

/-- Pointwise image of a fork. -/
def Fork.map (f : Fork p n E R) : Fork p n E S where
  fst := f.fst.map φ
  snd := f.snd.map φ

theorem Branch.map_out (g : Branch p n E R) (d : ℕ) :
    (g.map φ).out d = sigMap φ (g.out d) := by
  simp [out, map]

theorem Fork.map_raw (f : Fork p n E R) (ctrl) (d : ℕ) :
    (f.map φ).raw ctrl d = sigMap φ (f.raw ctrl d) := by
  simp [raw, map, Branch.map_out, sigMap_scramble]

include hv

theorem Branch.Valid.map {g : Branch p n E R} {W U X Y} (hg : g.Valid V W U X Y) :
    (g.map φ).Valid V' W U (sigMap φ X) (sigMap φ Y) where
  sum_x := by rw [← hg.sum_x, map_sum]; rfl
  sum_y := by rw [← hg.sum_y, map_sum]; rfl
  sum_w i j := by
    change (∑ l, sigMap φ (g.w i j l)) = sigMap φ (g.x i) * sigMap φ (g.y j)
    rw [← map_sum, hg.sum_w, map_mul]
  held_x i := ((hg.held_x i).sigMap φ).mono_view hv
  held_y j := ((hg.held_y j).sigMap φ).mono_view hv
  held_w i j l := ((hg.held_w i j l).sigMap φ).mono_view hv

variable {s : Setup p V n R} {f : Fork p n E R} {x u a v : Sig n E R}

theorem Fork.Valid.map (hf : f.Valid s a v) :
    (f.map φ).Valid (s.map φ hv) (sigMap φ a) (sigMap φ v) :=
  ⟨hf.fst.map φ hv, hf.snd.map φ hv⟩

theorem Gap.map (sp : Gap p V x u a) :
    Gap p V' (sigMap φ x) (sigMap φ u) (sigMap φ a) where
  add_eq := by rw [← sp.add_eq, map_add]
  held_up := (sp.held_up.sigMap φ).mono_view hv
  held_down := (sp.held_down.sigMap φ).mono_view hv

theorem Run.map {d : ℕ} (hr : Run s u a d v) :
    Run (s.map φ hv) (sigMap φ u) (sigMap φ a) d (sigMap φ v) := by
  induction hr with
  | start sp => exact .start (sp.map φ hv)
  | @step d v v' a' f _ hf sp ih =>
    refine .step (a' := sigMap φ a') ih (hf.map φ hv) ?_
    rw [Fork.map_raw]
    exact sp.map φ hv

theorem Fork.Final.map (hf : f.Final s) : (f.map φ).Final (s.map φ hv) := by
  obtain ⟨_, _, _, hr, hf⟩ := hf
  exact ⟨_, _, _, hr.map φ hv, hf.map φ hv⟩

/-- Applying a ring map to a pulse. -/
theorem Pulse.map {o : Sig n E R} (ho : Pulse s o) :
    Pulse (s.map φ hv) (sigMap φ o) := by
  obtain ⟨f, hf, rfl⟩ := ho
  exact ⟨_, hf.map φ hv, f.map_raw φ _ _⟩

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Spread
end

section
/-!
### Main nodes of an abstract pulse

Every run vector is derived at its stage degree, with height bounded
by three times the degree. We record similar facts for branch packets.
-/

open OAI.NumberTheory.Transcendence.Tensor (Plane)

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Spread

variable {q n : ℕ} {p : Params q} {E : Type} {V : View Plane E} {R : Type}
variable [CommRing R] {s : Setup p V n R} {d h : ℕ} {x y : Sig n E R}

namespace Derived

theorem pos (hx : Derived s d h x) : 0 < d := by
  induction hx <;> omega

/-- Derived signals held on common cell. -/
theorem held (hx : Derived s d h x) : Held V p.Kcom x := by
  induction hx with
  | input => exact s.hY.mono p.Kcom_le_inputCell
  | mono _ _ ih => exact ih
  | zero => exact .zero
  | sub _ _ ix iy => exact ix.sub iy
  | perm _ hπ ih => exact ih.scramble (fun z hz ↦ hπ z (p.Kcom_le_S hz))
  | gap _ sp => exact sp.held_up.mono p.Kcom_le_Kup
  | fan _ hw i => exact (hw i).mono le_sup_left
  | filtered _ _ _ _ _ hw => exact (hw _).mono le_sup_left

theorem neg (hx : Derived s d h x) : Derived s d h (-x) := by
  simpa using (Derived.zero hx.pos).sub hx

theorem add (hx : Derived s d h x) (hy : Derived s d h y) :
    Derived s d h (x + y) := by
  simpa using hx.sub hy.neg

theorem sum {I : Type} {t : Finset I} {z : I → Sig n E R} (hd : 0 < d)
    (hz : ∀ i ∈ t, Derived s d h (z i)) :
    Derived s d h (∑ i ∈ t, z i) :=
  Finset.sum_induction _ _ (fun _ _ ↦ add) (zero hd) hz

theorem gap_down (hx : Derived s d h x) {u a : Sig n E R}
    (sp : Gap p V x u a) : Derived s d h a := by
  simpa [← sp.add_eq] using hx.sub (hx.gap sp)

end Derived

theorem Setup.derived_b (s : Setup p V n R) :
    Derived s 1 1 s.b :=
  Derived.input.perm s.hctrl

namespace Branch.Valid

variable {g : Branch p n E R} {U : Cell} {X Y : Sig n E R}

theorem derived_x (hg : g.Valid V s.walls U X Y) (hU : p.Kcom ≤ U)
    (hX : Derived s 1 h X) (i : p.Bin) :
    Derived s 1 h (g.x i) :=
  .fan (hg.sum_x.symm ▸ hX)
    (fun _ ↦ (hg.held_x _).mono (sup_le_sup_right hU _)) i

theorem derived_y (hg : g.Valid V s.walls U X Y)
    (hY : Derived s d h Y) (j : p.Bin) :
    Derived s d h (g.y j) :=
  .fan (hg.sum_y.symm ▸ hY)
    (fun _ ↦ (hg.held_y _).mono (sup_le_sup_right p.Kcom_le_Kup _)) j

theorem derived_w (hg : g.Valid V s.walls U X Y) (hU : p.Kcom ≤ U)
    (hX : Derived s 1 h X) (hY : Derived s d h Y)
    {i j l : p.Bin} (hr : i.Retain j l (d + 1)) :
    Derived s (d + 1) (h + 1) (g.w i j l) :=
  .filtered (hg.derived_x hU hX i) (hg.derived_y hY j)
    ((hg.held_x i).mono (sup_le_sup_right hU _))
    ((hg.held_y j).mono (sup_le_sup_right p.Kcom_le_Kup _))
    (hg.sum_w i j) (hg.held_w i j) hr

theorem derived_out (hg : g.Valid V s.walls U X Y) (hU : p.Kcom ≤ U)
    (hX : Derived s 1 h X) (hY : Derived s d h Y) :
    Derived s (d + 1) (h + 1) (g.out (d + 1)) := by
  have hd : 0 < d + 1 := Nat.succ_pos _
  exact .sum hd (fun _ _ ↦ .sum hd (fun _ _ ↦ .sum hd fun _ hl ↦
    hg.derived_w hU hX hY (mem_retained.mp hl)))

end Branch.Valid

variable {u a v : Sig n E R} {f : Fork p n E R}

theorem Fork.Valid.derived_raw (hf : f.Valid s a v) (ha : Derived s 1 (h + 1) a)
    (hv : Derived s d h v) :
    Derived s (d + 1) (h + 3) (f.raw s.ctrl (d + 1)) := by
  have hv' : Derived s d (h + 1) (scramble s.ctrl⁻¹ v) := hv.perm s.hctrl_inv
  have hY : Derived s 1 (h + 1) s.Y := Derived.input.mono (Nat.zero_le _)
  have hf₁ := hf.fst.derived_out p.Kcom_le_inputCell hY hv'
  have hf₂ := hf.snd.derived_out p.Kcom_le_Kdown ha (hv.mono (Nat.le_succ h))
  exact (hf₁.perm s.hctrl).sub (hf₂.mono (Nat.le_succ _))

theorem Run.derived_u (hr : Run s u a d v) : Derived s 1 1 u :=
  s.derived_b.gap hr.initial

theorem Run.derived_a (hr : Run s u a d v) : Derived s 1 1 a :=
  s.derived_b.gap_down hr.initial

theorem Run.derived (hr : Run s u a d v) : Derived s d (3 * d) v := by
  induction hr with
  | start sp =>
    exact (s.derived_b.gap sp).mono (by decide)
  | step prev hf sp ih =>
    rw [Nat.mul_succ]
    exact (hf.derived_raw (prev.derived_a.mono (Nat.succ_pos _)) ih).gap sp

theorem Run.derived_raw (hr : Run s u a d v) (hf : f.Valid s a v) :
    Derived s (d + 1) (3 * (d + 1)) (f.raw s.ctrl (d + 1)) := by
  rw [Nat.mul_succ]
  exact hf.derived_raw (hr.derived_a.mono (Nat.succ_pos _)) hr.derived

theorem Pulse.derived {o : Sig n E R} (ho : Pulse s o) : Derived s p.k (3 * p.k) o := by
  rcases ho with ⟨f, ⟨u, a, v, hr, hf⟩, rfl⟩
  simpa only [Nat.sub_add_cancel p.k_pos] using hr.derived_raw hf

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Spread
end

section
/-!
### Pulse construction, statement

For any initial labels and view with the specified access to
controller and inputs, we can realize the abstract pulse circuit
on an extension with bounded birth error. The **final fork** is
particularly important: we bound the sizes of the packets being
multiplied there, as well as of the output.

Here lead and full values are run together, in the product ring.
-/

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Spread

open Birth NumberField

/-- A vector of paired signals has both components within log width `h`. -/
def Narrow {n : ℕ} {E R : Type} [Semiring R] (x : Sig n E (R × R)) (h : ℝ) : Prop :=
  ∀ i e, WidthLE (x i e).1 h ∧ WidthLE (x i e).2 h

/-- Width control on all pairs of factors in a branch. -/
def BranchNarrow {q n : ℕ} {p : Params q} {E R : Type} [Semiring R]
    (b : Branch p n E (R × R)) (h : ℝ) : Prop :=
  (∀ i, Narrow (b.x i) h) ∧ (∀ j, Narrow (b.y j) h)

/-- Pulse circuit construction with last-fork width bounds. -/
abbrev Construction : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], ∃ C : ℝ, ∀ {q} (p : Params q), C ≤ p.B →
    ∀ {n} (S : State) (ctrl : S.E → Equiv.Perm (Fin n)) (Y : Sig n S.E (𝓞 K × 𝓞 K)),
      S.center.HoldsOn p.S ctrl → Held S.view p.inputCell Y → Narrow Y (Real.log p.B) →
      ∃ (T : State) (f : Hom S T), Born f (n / p.B ^ 120 : ℝ) ∧
        ∃ s : Setup p T.view n (𝓞 K × 𝓞 K),
          s.ctrl = ctrl ∘ f ∧ s.Y = (fun i => Y i ∘ f) ∧
          ∃ g : Fork p n T.E (𝓞 K × 𝓞 K), g.Final s ∧
            Narrow (g.raw s.ctrl p.k) (p.k * Real.log p.B ^ 4) ∧
            BranchNarrow g.fst (p.k * Real.log p.B ^ 4) ∧
            BranchNarrow g.snd (p.k * Real.log p.B ^ 4)

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Spread
end

#print axioms OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Spread.Pulse.map
#print axioms OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Spread.Pulse.derived
#print axioms OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Spread.Construction
