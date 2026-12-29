import Batteries.Tactic.OpenPrivate
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.PhaseA
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.PhaseAWeave
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.PhaseALoomHost
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.PhaseBOutput
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.PhaseBSlabs
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.HostSimulate
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.DiskRouting
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.SeparatorMeso
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.SeparatorNumeric
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.HostCodec
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.DSLArithmetic
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.Bound
import AxisTables
import OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Extension
import OAI.NumberTheory.Transcendence.Schanuel.Cube.Geodesic
import OAI.NumberTheory.Transcendence.Tensor.WireGeometry.Crossing
import OrbInput
import OAI.NumberTheory.Transcendence.Schanuel.Cube.Amplification
import HorizonChosen
import BridgeFirst
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.GrammarStep
import Mathlib.Order.Filter.AtTopBot.Basic
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.SeparatorConstruction
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.SeparatorTree
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.DiskPanel
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.PatchFinish
import Mathlib.Analysis.SpecificLimits.Normed
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.DSLGrid
import CylinderShop
import RootedPrice
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.PatchStraighten
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.PatchInitial
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Logic.Equiv.Fin.Basic


/-!
# A pointwise obstruction with two specified compression calls

Adapted from OpenAI math, Tensor/Diagonal/{PhaseA,PhaseBSlabs,
PhaseBOutput,Final}, revision 0a7d702ba75db81ba09de7600adeefcd637588c1,
Apache-2.0. The two calls have a common size bound. The first library
has one member. The second has its specified index and terminal family.
Neither call asks for all libraries or any second scale.
-/
noncomputable section
namespace PrimeOrb.Two
open OAI.NumberTheory.Transcendence.Tensor.Diagonal
open private PhaseA.p PhaseA.z PhaseA.arity_pos PhaseA.host_slab PhaseA.bus
  PhaseA.small PhaseA.near PhaseA.Comp
  from OAI.NumberTheory.Transcendence.Tensor.Diagonal.PhaseA
set_option linter.concreteInstances false
set_option exponentiation.threshold 6000
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000

abbrev volumeA := peak + 10^10
abbrev size := (10:ℕ)^1400

def First (s : Scale) : Prop :=
  ∀ a : Slab s.arity, a.Small (s.B size) (s.B 100) →
    Nonempty (Grammar.Compression s volumeA 100 (fun _ : Unit => a))

def Second (s : Scale) : Prop :=
  ∀ S : (n : Recut.Index s) → Slab (Recut.terminals n),
    (∀ n, (S n).Small (s.B size) (s.B 10000)) →
    Nonempty (Grammar.Compression s Recut.recutIndex 10000 S)

variable {s : Scale}

theorem first [SparseGenus] [HasMeso] (h : First s) (F : Host s) (hf : F.Fast) :
    ∃ A : Soup s, A.SmallA ∧ A.FastA ∧ ∀ x, Near (1/4) (F.val x) (A.val x) := by
  obtain ⟨a,small_a,ha⟩ := PhaseA.host_slab hf
  have hw : PhaseA.p ≤ size := Nat.pow_le_pow_right (by decide : 0 < 10) (by decide)
  obtain ⟨c⟩ : Nonempty (PhaseA.Comp a) :=
    h a (small_a.mono (s.B_mono hw) le_rfl)
  obtain ⟨A,sa,fa,v⟩ := Loom.exists_soup ((PhaseA.small c).fast)
    ((PhaseA.bus c).regular (PhaseA.bus c).correct)
  exact ⟨A,sa,fa,fun x => by rw [v]; exact PhaseA.near c ha x⟩

theorem second (h : Second s) (A : Soup s) (small : A.SmallA) (fast : A.FastA) :
    ∃ B : Soup s, B.SmallB ∧ B.FastB ∧ ∀ x, Near (1/4) (A.val x) (B.val x) := by
  obtain ⟨f⟩ := fast
  let u : Recut.Starter s := ⟨A, small, f⟩
  obtain ⟨S,hs,spec⟩ := u.slabs
  obtain ⟨c⟩ := h S hs
  let E : Recut.Stage u := ⟨S,spec,c⟩
  refine ⟨E.output, E.small, E.fast, fun x => ?_⟩
  rw [E.value_eq]
  exact E.value_near x

theorem obstruction [SparseGenus] [HasMeso] (host : HostDiagonal) (s : Scale)
    (a : First s) (b : Second s) : False := by
  obtain ⟨F,hfast,switch⟩ := host s
  obtain ⟨A,small,fast,before⟩ := first a F hfast
  obtain ⟨B,hsize,hrun,after⟩ := second b A small fast
  obtain ⟨x,jump⟩ := switch B hsize hrun
  have h := ((before x).trans (after x)).diag jump
  norm_num at h

theorem pointwise (s : Scale) : ¬ (First s ∧ Second s) := by
  let : SparseGenus := SparseGenus.assemblyStep
  let : HasMeso := @HasMeso.assemblyStep Graded.Numeric.assemblyStep
  exact fun h => obstruction Host.assemblyStep s h.1 h.2

theorem not_compressible : ¬ HasCompression := by
  intro h
  obtain ⟨ta, a⟩ := h size volumeA 100 le_rfl
  obtain ⟨tb, b⟩ := h size Recut.recutIndex 10000 (by decide)
  obtain ⟨s,hs⟩ := Scale.exists_large (max ta tb)
  obtain ⟨ha,hb⟩ := max_le_iff.mp hs
  exact pointwise s ⟨fun _ small => a s ha _ (fun _ => PhaseA.arity_pos s) (fun _ => small),
    fun S small => b s hb S Recut.terminals_pos small⟩

end PrimeOrb.Two
end
#print axioms PrimeOrb.Two.first
#print axioms PrimeOrb.Two.second
#print axioms PrimeOrb.Two.obstruction
#print axioms PrimeOrb.Two.pointwise
#print axioms PrimeOrb.Two.not_compressible


/-!
# Two records in one lookup

Adapted from OpenAI math, Tensor/Diagonal/{PhaseALoomHost,PhaseA},
revision 0a7d702ba75db81ba09de7600adeefcd637588c1 (Apache-2.0).
The loom and its predicates are unchanged. The record count is now
bounded using one quarter of the actual lookup width. In particular
two records and both port tags fit in one lookup.
-/
noncomputable section
-- Use the same decision procedure for finite indices as the original loom.
attribute [local instance 2000] instDecidableEqFin Fintype.decidablePiFintype
set_option linter.concreteInstances false
set_option maxHeartbeats 2100000
set_option maxRecDepth 6500
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal

namespace Bus

variable {s : Scale}

/-- The required Kit size bounds. -/
structure Wide (B : Bus s) : Prop where
  dim : Nat.card B.D ≤ s.B 1
  rows : Nat.card B.kit.R ≤ 2^(s.B 1000 / 4)
  charge (r : B.kit.R) (d : B.D) : |B.kit.charge r d| ≤ 2^(s.B 1)
  slope (d : B.D) : |B.gate.slope d| ≤ 1
  limit (d : B.D) : |B.gate.limit d| ≤ s.D

variable {B : Bus s}

open Codec

set_option exponentiation.threshold 6000

namespace Wide

local notation "W" => s.mesoWidth
local notation "K" => s.loomBudget
local notation "Q" => s.B (10^9)
local notation "R" => s.B (10^10)
local notation "Z" => s.B (10^12)

theorem tile_len (h : B.Wide) : (tiny B.kit.R).len ≤ (s.B 1000 / 4) := by
  rw [len_tiny, Nat.clog_le_iff_le_pow (by decide)]
  exact h.rows

theorem single (h : B.Wide) : (tiny B.kit.R).len ≤ s.B 1000 :=
  h.tile_len.trans (Nat.div_le_self _ _)

theorem double (h : B.Wide) :
    (tiny B.kit.R).len + 2 + ((tiny B.kit.R).len + 2) ≤ s.mesoWidth := by
  have : 8 ≤ s.B 1000 := by diag_bound s
  have := h.tile_len
  unfold Scale.mesoWidth
  omega

theorem narrow (h : B.Wide) : (tiny B.kit.R).len ≤ max 4 W :=
  le_trans h.single (le_max_right _ W)

variable {σ : Type} {S : Signals σ}

theorem preamble (h : B.Wide) {r : σ → B.Record} (hr : B.recordCodec.Easy W S 0 r) :
    Test W S Q (fun x => B.Preamble (r x)) := by
  have first (a) : Bit W S 0 (fun x => s.headerBit (r x).1 a) := hr.fst _
  let check (a) := (hr.snd.gate_test h.narrow (fun t => B.kit.terminal t = some (s.early a))).imp
    ((hr.snd.gate h.narrow B.kit.bit).eq (first a))
  have hl : s.headerLen ≤ 3*s.L+2 := s.header_len
  exact (Test.all check).mono (by
    rw [Nat.card_fin, Nat.mul_zero]
    diag_bound s [hl])

theorem link (h : B.Wide) {d d' : σ → Dart B.Record}
    (hd : (B.recordCodec.prod port).Easy W S 0 d)
    (hd' : (B.recordCodec.prod port).Easy W S 0 d') :
    Test W S R (fun x => B.Linked (d x) (d' x)) := by
  have tiles := (hd.fst.snd.prod hd.snd).prod (hd'.fst.snd.prod hd'.snd)
  have hr := hd.fst.fst
  have hr' := hd'.fst.fst
  have gate (p : Dart B.kit.R × Dart B.kit.R → Prop) :
      Test W S 1 (fun x => p (B.forget (d x), B.forget (d' x))) :=
    (tiles.gate_test (by
      apply le_trans _ (le_max_right _ _)
      simp only [len_prod, len_port]
      change (tiny B.kit.R).len + 2 + ((tiny B.kit.R).len + 2) ≤ W
      exact h.double) p).mono (by simp)
  have outer (i) :=
    (gate (fun a => B.Bridge a.1 a.2 i)).and
      ((hr'.fst.eq (s.easy_neighbor hr.fst i)).and (hr'.snd.snd.eq hr.snd.snd))
  have inner := (gate (fun a => B.Internal a.1 a.2)).and (hr'.eq hr)
  exact (inner.or (Test.ex outer)).mono (by
    rw [Nat.card_fin]
    diag_bound s [s.header_len, s.pin_len, s.pid_len.le])

theorem test (h : B.Wide) :
    Test W B.recordCodec.env.src K B.loom.test := by
  have hr : B.recordCodec.env.Easy W B.recordCodec.env.src 0 id := .id _
  exact ((h.preamble hr.self).and
    (Test.all fun i => h.link (hr.self.prod (.const i)) (hr.nbr i))).mono (by
      rw [Nat.card_fin]; diag_bound s)

theorem pin_bound (i : s.Pin) : (i.val : ℤ).natAbs ≤ s.D := by
  simpa using Nat.le_of_lt_succ i.isLt

theorem step_bound (h : B.Wide) (i : s.Pin) (d : B.D) :
    (B.gate.slope d * s.shift i).natAbs ≤ s.D := by
  rw [Int.natAbs_mul, Scale.shift, Int.natAbs_neg]
  have h₁ : (B.gate.slope d).natAbs ≤ 1 := by
    apply Int.ofNat_le.mp; simpa using h.slope d
  exact (Nat.mul_le_mul h₁ (pin_bound i)).trans_eq (Nat.one_mul _)

theorem offset_bound (h : B.Wide) (i : s.Pin) (d : B.D) :
    (B.offset i d).natAbs ≤ s.D + s.D := by
  have h₂ : (B.gate.limit d).natAbs ≤ s.D := by
    apply Int.ofNat_le.mp; simpa using h.limit d
  exact (Int.natAbs_sub_le ..).trans (Nat.add_le_add (h.step_bound i d) h₂)

theorem charge_tile (h : B.Wide) (t : B.kit.R) (d : B.D) :
    (B.kit.charge t d).natAbs ≤ 2^(s.B 1) := by
  have : ((B.kit.charge t d).natAbs : ℤ) ≤ ((2^(s.B 1) : ℕ) : ℤ) := by
    simpa using h.charge t d
  exact Int.ofNat_le.mp this

theorem exp_bound (h : B.Wide) (r : B.Record) :
    (B.loom.exp r).natAbs ≤ 2^Q := by
  have hs : (B.bonus s.shift r).natAbs ≤ s.D := by
    rw [bonus]
    split
    · rw [Scale.shift, Int.natAbs_neg]
      exact pin_bound _
    · exact Nat.zero_le _
  exact (Int.natAbs_add_le ..).trans
    ((Nat.add_le_add hs (h.charge_tile ..)).trans (by diag_bound s))

theorem charge_bound (h : B.Wide) (r : B.Record) (d : B.D) :
    (B.loom.charge r d).natAbs ≤ 2^Q := by
  have hs : (B.bonus B.offset r d).natAbs ≤ s.D+s.D := by
    rw [bonus]
    split
    · exact h.offset_bound ..
    · exact Nat.zero_le _
  exact (Int.natAbs_add_le ..).trans
    ((Nat.add_le_add (h.charge_tile ..) hs).trans (by diag_bound s))

theorem fast (h : B.Wide) : B.loom.Fast B.recordCodec := by
  let src := B.recordCodec.src
  have r : B.recordCodec.Easy W src 0 id := .id _
  have mark : Bit W src 1 (fun t => B.marked t.2) :=
    (r.snd.gate h.narrow B.marked).mono (by rw [Nat.mul_zero])
  have anchor : Test W src Q (fun t => B.marked t.2 ∧ t.1.1 = s.origin) :=
    (mark.test.and (r.fst.fst.eq_const s.origin)).mono (by
      rw [s.pid_len]
      diag_bound s)
  have shift : Digits W src R (fun t => s.shift t.1.2.2) :=
    (r.fst.snd.snd.fin_val.cast.neg Q
      (fun _ => (pin_bound _).trans (by diag_bound s))).mono (by diag_bound s)
  have offset (d : B.D) : Digits W src Z (fun t => B.offset t.1.2.2 d) := by
    have a : Digits W src 0 (fun _ => B.gate.slope d) := .const _
    have b : Digits W src 0 (fun _ => B.gate.limit d) := .const _
    have c := a.mul shift Q (fun _ => (h.step_bound _ d).trans (by diag_bound s))
    exact (c.sub b Q (fun _ => (h.offset_bound _ d).trans (by diag_bound s))).mono
      (by diag_bound s)
  have zero : Digits W src 0 (fun _ => 0) := .const _
  have tile (d : B.D) : Digits W src 1 (fun t => B.kit.charge t.2 d) :=
    (r.snd.gate_digits h.narrow (fun v => B.kit.charge v d)).mono (by rw [Nat.mul_zero])
  have le : 2^Q ≤ 2^K := by diag_bound s
  refine {
    dim := h.dim
    row_fast := (s.fast_headerCodec.prod (fast_short h.narrow)).mono
      (by diag_bound s [h.single])
    test := h.test
    mark := mark.mono (s.B_pos _)
    label := (r.fst.fst.prod r.fst.snd.fst).mono (Nat.zero_le _)
    weight := (r.snd.gate_digits h.narrow B.kit.wt).mono (by rw [Nat.mul_zero]; diag_bound s)
    exp := ((Digits.ite anchor shift zero).add (tile B.gate.τ) Q h.exp_bound).mono (by diag_bound s)
    exp_small := fun t => (h.exp_bound t).trans le
    charge := fun d => ?_
    charge_small := fun t d => (h.charge_bound t d).trans le
  }
  have bonus : Digits W src (Q+Z+0+1) (fun t => B.bonus B.offset t d) :=
    (Digits.ite anchor (offset d) zero).congr (by intro t; rw [Bus.bonus]; split <;> rfl)
  exact ((tile d).add bonus Q (fun t => h.charge_bound t d)).mono (by diag_bound s)

end Wide
end Bus

end OAI.NumberTheory.Transcendence.Tensor.Diagonal

namespace PrimeOrb.Wide
open Classical
open OAI.NumberTheory.Transcendence.Tensor.Diagonal
open private PhaseA.p PhaseA.host_slab PhaseA.Works PhaseA.sum_host PhaseA.calls PhaseA.total
  from OAI.NumberTheory.Transcendence.Tensor.Diagonal.PhaseA

set_option exponentiation.threshold 6000

variable {s : Scale}

abbrev Comp (slab : Slab s.arity) :=
  Grammar.Compression s Two.volumeA 900 (fun _ : Unit => slab)

def First (s : Scale) : Prop :=
  ∀ a : Slab s.arity, a.Small (s.B Two.size) (s.B 100) →
    ∃ c : Comp a, Nat.card (c.kit ()).R ≤ 2^(s.B 1000/4)

variable {slab : Slab s.arity} (c : Comp slab)

abbrev bus : Bus s where
  D := c.D
  kit := c.kit ()
  gate := c.costGate

theorem wide (h : Nat.card (c.kit ()).R ≤ 2^(s.B 1000/4)) : (bus c).Wide where
  dim := c.dim
  rows := h
  charge := (c.tiny _).charge
  slope := c.slope
  limit := c.limit

theorem bounded : (bus c).Bounded := by
  intro x t ht
  obtain ⟨size,lo,hi⟩ :=
    c.bounds _ (PhaseA.total s) _ _ (s.shift_nonpos t.1.1) t.2 ht
  exact ⟨size.trans (by unfold Two.volumeA; diag_bound s), lo, hi⟩

theorem near [SparseGenus] {F : Host s} (h : PhaseA.Works slab F) (x : s.Input) :
    Near (1/4) (F.val x) ((bus c).loom.val x) := by
  rw [PhaseA.sum_host h x, (bus c).loom_val (bounded c) (bus c).correct,
    show (1/4 : ℝ) = err 2 by norm_num [err]]
  exact Near.sum_budget
    (fun a _ => c.near _ (PhaseA.total s) (s.query x a) _ (s.shift_nonpos a.1))
    (by rw [Finset.card_univ]; exact PhaseA.calls s)
    (by unfold Two.volumeA; diag_bound s)

theorem first [SparseGenus] [HasMeso] (h : First s) (F : Host s) (hf : F.Fast) :
    ∃ A : Soup s, A.SmallA ∧ A.FastA ∧ ∀ x, Near (1/4) (F.val x) (A.val x) := by
  obtain ⟨a,small_a,ha⟩ := PhaseA.host_slab hf
  have hw : PhaseA.p ≤ Two.size := Nat.pow_le_pow_right (by decide : 0 < 10) (by decide)
  obtain ⟨u,hu⟩ := h a (small_a.mono (s.B_mono hw) le_rfl)
  obtain ⟨A,sa,fa,v⟩ := Loom.exists_soup (wide u hu).fast ((bus u).regular (bus u).correct)
  exact ⟨A,sa,fa,fun x => by rw [v]; exact near u ha x⟩

end PrimeOrb.Wide
end
#print axioms OAI.NumberTheory.Transcendence.Tensor.Diagonal.Bus.Wide.double
#print axioms OAI.NumberTheory.Transcendence.Tensor.Diagonal.Bus.Wide.fast
#print axioms PrimeOrb.Wide.near
#print axioms PrimeOrb.Wide.first


/-!
# Four sites suffice to state the geometric input

The menu is the one in AxisTables. The comparison and geodesic steps adapt
RootedPrice and OpenAI math, Schanuel/TensorPrice/Square, revision
0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.
We retain the full transaction, including spectators. The argument below
does not assume the cylinder matrix obstruction.
-/
noncomputable section
namespace PrimeOrb.Four
open OAI.NumberTheory.Transcendence Tensor Schanuel.TensorPrice
open WireGeometry Diagonal Crossing Filter FieldTarget.AxisTables
open scoped Classical Pointwise
set_option maxHeartbeats 1100000
set_option maxRecDepth 5500

/-- Failure of the transaction for this one menu. -/
def Failure : Prop := ¬ AsymptoticOrder {(cross 1).obj} stock

/-- One log price at four labelled sites. -/
def Witness : Prop := ∃ p : Price ℚ S, NonTree p.d

/-- The same four sites can be normalized to the corners of a square. -/
def Square : Prop := ∃ p : Price ℚ S, p (cross 1).obj = 4 ∧
  p (horiz 1).obj = 2 * Real.sqrt 2 ∧ p (vert 1).obj = 2 * Real.sqrt 2

theorem pair_cost (p : Price ℚ S) (a b c d : S) :
    p (pair a b c d 1).obj = p.d a b + p.d c d :=
  p.mul (Raw.edge_ne ℚ a b (Label 1)) (Raw.edge_ne ℚ c d (Label 1))

theorem of_failure (h : Failure) : Witness := by
  unfold Witness
  by_contra! no
  apply h
  refine AsymptoticOrder.of_prices {(cross 1).obj} stock
    (Set.finite_singleton _) ?_ ((Set.finite_singleton _).insert _) live ?_
  · exact ⟨(cross 1).obj, rfl, mul_ne_zero (Raw.edge_ne ℚ (0:S) 2 (Label 1))
      (Raw.edge_ne ℚ (1:S) 3 (Label 1))⟩
  rintro p _ (rfl : _ = (cross 1).obj)
  have g : p (cross 1).obj ≤ max (p (horiz 1).obj) (p (vert 1).obj) := by
    rw [pair_cost, pair_cost, pair_cost, p.d_symm 1 2, add_comm (p.d 2 1)]
    exact le_of_not_gt fun gt => no p ⟨0,2,1,3,gt⟩
  rcases le_max_iff.mp g with g|g
  · exact ⟨_, .inl rfl, g⟩
  · exact ⟨_, .inr rfl, g⟩

/-- This direction uses the transaction axiom and relabelling only. -/
theorem failure_of_witness (w : Witness) : Failure := by
  obtain ⟨p,a,b,c,e,h⟩ := w
  let f : S → S := ![a,c,b,e]
  let q := p.pull f
  intro buy
  obtain ⟨z,hz,hz'⟩ := q.tx ((Set.finite_singleton _).insert _) live buy
  rcases hz with (rfl|rfl)
  · rw [pair_cost,pair_cost] at hz'
    simp only [q, Price.d_pull] at hz'
    exact (lt_of_le_of_lt (le_max_left _ _) h).not_ge hz'
  · rw [pair_cost,pair_cost,q.d_symm 1 2,add_comm (q.d 2 1)] at hz'
    simp only [q, Price.d_pull] at hz'
    exact (lt_of_le_of_lt (le_max_right _ _) h).not_ge hz'

theorem failure_iff_witness : Failure ↔ Witness := ⟨of_failure, failure_of_witness⟩

attribute [local instance] PriceGeometry.assemblyStep

theorem rational_plane (w : Witness) : ∃ p : Price ℚ Plane, p.d = dist := by
  obtain ⟨p,h⟩ := w
  have : Schanuel.Cube.Geodesic.Geometry ℚ :=
    ⟨wirelaws (Rat.castHom ℂ), Price.compact, stretch⟩
  exact Schanuel.Cube.Geodesic.plane p h

/-- Normalization uses the geodesic theorem. Its conclusion is exact. -/
theorem normalized (u : ∃ p : Price ℚ Plane, p.d = dist) : Square := by
  obtain ⟨p,hp⟩ := u
  let a : Plane := WithLp.toLp 2 ![(1:ℝ),0]
  let b : Plane := WithLp.toLp 2 ![(0:ℝ),1]
  let f : S → Plane := ![a,b,-a,-b]
  have root : Real.sqrt 4 = 2 := (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).mpr (by norm_num)
  refine ⟨p.pull f, ?_, ?_, ?_⟩
  all_goals
    rw [pair_cost, Price.d_pull, Price.d_pull, hp]
    norm_num [f,a,b, EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.dist_eq, two_mul, root]


theorem failure_of_square (s : Square) : Failure := by
  obtain ⟨p,h,h₁,h₂⟩ := s
  have sep : 2 * Real.sqrt 2 < 4 := by
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]
  intro buy
  obtain ⟨z,hz,hz'⟩ := p.tx ((Set.finite_singleton _).insert _) live buy
  rcases hz with (rfl|rfl)
  · rw [h,h₁] at hz'
    exact sep.not_ge hz'
  · rw [h,h₂] at hz'
    exact sep.not_ge hz'

theorem failure_iff_square : Failure ↔ Square :=
  ⟨fun h => normalized (rational_plane (of_failure h)), failure_of_square⟩

theorem plane (w : Witness) (K : Type) [Field K] [CharZero K] :
    ∃ q : Price K Plane, q.d = dist := by
  obtain ⟨u,e⟩ := rational_plane w
  obtain ⟨q,g⟩ := extend_field (Rat.castHom K) u
  exact ⟨q, (extended_d _ u q g).trans e⟩

theorem laws (w : Witness) : Schanuel.TensorPrice.Laws where
  splice := splice
  compare := AsymptoticOrder.of_prices
  wirelaws := wirelaws
  stretch := stretch
  plane K := plane w K
  compact := Price.compact
  lift := extend_field
  profile := profile
  summation p := p.summation
  wire p a b _ := p.edge a b
  label p := fun g _ => p.label g
  width_mono p := fun _ _ => p.width_mono
  d_width p := p.d_width
  width_star p := p.width_star
  cost p r := p.cost r
  colocate := Price.colocate
  move := Price.move

end PrimeOrb.Four
end
#print axioms PrimeOrb.Four.failure_iff_witness
#print axioms PrimeOrb.Four.failure_iff_square
#print axioms PrimeOrb.Four.laws


/-!
# Price supply with the four-site input exposed

The field and descent steps adapt OrbFoundation and the device of OpenAI
math at 0a7d702ba75db81ba09de7600adeefcd637588c1 (Apache-2.0).
The old suppliers remain in the imports for a dependency audit.
-/
noncomputable section
namespace PrimeOrb.Four
open FieldTarget FieldTarget.AxisPrice
open OAI.NumberTheory.Transcendence Tensor Schanuel.TensorPrice Schanuel.Cube
open OAI.NumberTheory.ExtendedRiemannHypothesis (ColdPrice)
open private Challenge.wins from OAI.NumberTheory.Transcendence.Schanuel.Cube.Amplification
set_option linter.concreteInstances false
set_option maxHeartbeats 1200000

theorem field_price (w : Witness) {K : Type} [Field K] [NumberField K] (e : K →+* ℂ) :
    ∃ C : ColdPrice K, Radius C ∧ IntegerTP C := by
  let : Laws := laws w
  let := Geodesic.geometry e
  obtain ⟨p, hp⟩ := base (K := K)
  exact OrbPriceInput.of_pairs e hp.dist hp.homog (pairs_of_square (reduction Challenge.wins hp))

end PrimeOrb.Four

namespace PrimeOrb.Four
open FieldTarget FieldTarget.AxisPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis
open Primes Activation.Extraction
set_option linter.concreteInstances false

theorem local_product (w : Witness) : Price.LocalProductFormula := by
  intro K _ _
  obtain ⟨C, rad, tp⟩ := field_price w K.subtype
  exact ⟨C, thermalize C (height rad) tp⟩

theorem global_product (w : Witness) :
    ∃ H : ColdPrice (AlgebraicClosure ℚ), H.ProductFormula :=
  Price.LocalProductFormula.global (local_product w)

/-- Every digit choice uses the same global price and any chosen embedding. -/
theorem universal (w : Witness) :
    ∃ H : ColdPrice (AlgebraicClosure ℚ), H.ProductFormula ∧
      ∀ {K : Type} [Field K] [NumberField K] (Q : DigitPrime K)
        (i : K →+* AlgebraicClosure ℚ), ∃ J : ColdPrice (ZMod Q.q),
          IsReduction (H.global i) Q.res J := by
  obtain ⟨H,h⟩ := global_product w
  exact ⟨H, h, fun Q i => OrbArithmetic.reduction Q (h i)⟩

theorem pair (w : Witness) : type_of% (@_root_.OrbArithmetic.price_pair) := by
  intro K _ _ Q
  obtain ⟨H,h,r⟩ := universal w
  let i := (IsAlgClosed.lift : K →ₐ[ℚ] AlgebraicClosure ℚ).toRingHom
  obtain ⟨J,hJ⟩ := r Q i
  exact ⟨H,i,J,h i,hJ⟩

/-- Apply the exact two-input consumer template to the original target type. -/
theorem split
    (h₁ : type_of% (@_root_.FieldTarget.OrbMatrixInput.matrix_obstruction))
    (h₂ : type_of% (@_root_.FieldTarget.OrbPriceInput.local_product)) :
    type_of% (@_root_.OrbArithmetic.price_pair) := by
  intro K _ _ Q
  obtain ⟨H,h⟩ := Price.LocalProductFormula.global (A := AlgebraicClosure ℚ) (h₂ h₁)
  let i := (IsAlgClosed.lift : K →ₐ[ℚ] AlgebraicClosure ℚ).toRingHom
  obtain ⟨J,hJ⟩ := OrbArithmetic.reduction Q (h i)
  exact ⟨H,i,J,h i,hJ⟩

end PrimeOrb.Four
end
#print axioms PrimeOrb.Four.field_price
#print axioms PrimeOrb.Four.local_product
#print axioms PrimeOrb.Four.universal
#print axioms PrimeOrb.Four.pair
#print axioms PrimeOrb.Four.split


/-!
# Testing the identical gain on the two sides of the comparison

The comparison interface and gain definition are from OpenAI math
0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.
This proof keeps the same sample, prices, low inputs, output and lane count.
-/
noncomputable section
namespace PrimeOrb.Compare
open Filter Real NumberField FieldTarget OrbArithmetic
open OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis
open Primes Activation Activation.High Activation.Extraction Activation.LowSensors
open scoped Topology Classical
set_option linter.concreteInstances false
set_option maxRecDepth 6000
set_option maxHeartbeats 1250000
variable {K : Type} [Field K] [NumberField K] {Q : DigitPrime K} {P : ScaleParams}
variable {G : ColdPrice K} {J : ColdPrice (ZMod Q.q)} {C : ℕ} {E T : ℝ}

section
variable {L ι : Type} [Finite L] [Fintype ι] {n : ℕ}
  {V : View Plane L} {a : ι → Low Q L} {y : Fin n → L → 𝓞 K}

theorem full (G : ColdPrice K) (J : ColdPrice (ZMod Q.q)) (V : View Plane L)
    (a : ι → Low Q L) (y : Fin n → L → 𝓞 K) :
    jointGain G J V a n (fun l j => y j l) = gain G J V a y := rfl

theorem coarsen {β : Type} (f : L → β)
    (hf : ∀ l l', (∀ j, y j l = y j l') → f l = f l') :
    jointGain G J V a n f ≤ gain G J V a y := by
  unfold jointGain gain
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine sub_le_sub (sub_le_sub ?_ le_rfl) le_rfl
  apply J.center_mono
  intro u l l' he
  exact ⟨he.1,fun hu => hf l l' fun j => congrFun (he.2 hu) j⟩

/-- Every deterministic report has the same cap iff the complete tuple does. -/
theorem all_iff (G : ColdPrice K) (J : ColdPrice (ZMod Q.q)) (V : View Plane L)
    (a : ι → Low Q L) (y : Fin n → L → 𝓞 K) (T : ℝ) :
    (∀ {β : Type} (f : L → β), (∀ l l', (∀ j, y j l = y j l') → f l = f l') →
      jointGain G J V a n f ≤ T) ↔ gain G J V a y ≤ T :=
  ⟨fun h => h (fun l j => y j l) (fun _ _ e => funext e),
    fun h _ f hf => (coarsen f hf).trans h⟩
end

/-- A full tuple reaching a prescribed gain at one scale. -/
def AtGain (Q : DigitPrime K) (s : Scale Q.q P) (G : ColdPrice K)
    (J : ColdPrice (ZMod Q.q)) (C : ℕ) (T : ℝ) : Prop :=
  ∃ (L : Type) (_ : Finite L) (_ : Nonempty L) (ι : Type) (_ : Fintype ι)
    (n : ℕ) (_ : NeZero n) (V : View Plane L) (a : ι → Low Q L) (y : Fin n → L → 𝓞 K),
    Admissible Q s C V a y ∧ T ≤ gain G J V a y

theorem unbounded_iff (Q : DigitPrime K) (P : ScaleParams) (G : ColdPrice K)
    (J : ColdPrice (ZMod Q.q)) :
    UnboundedGain Q P G J ↔ ∃ C : ℕ, ∀ T : ℝ, ∀ᶠ s in Scale.large Q.q P,
      AtGain Q s G J C T := Iff.rfl

theorem compatible (Q : DigitPrime K) (s : Scale Q.q P) (C : ℕ) (T : ℝ) :
    Horizon.PriceTest Q s C (C * √(log s.m)) T ↔
      ∃ (A : Type) (_ : Field A) (_ : IsAlgClosed A) (H : ColdPrice A) (i : K →+* A)
        (J : ColdPrice (ZMod Q.q)), H.ProductFormulaAt i ∧ IsReduction (H.global i) Q.res J ∧
          AtGain Q s (H.restrict i) J C T := by
  constructor
  · rintro ⟨A,_,_,H,i,J,hp,hr,L,_,_,ι,_,n,_,V,a,y,adm,_,β,f,hf,lo⟩
    exact ⟨A,inferInstance,inferInstance,H,i,J,hp,hr,L,inferInstance,inferInstance,ι,
      inferInstance,n,inferInstance,V,a,y,adm,lo.trans (coarsen f hf)⟩
  · rintro ⟨A,_,_,H,i,J,hp,hr,L,_,_,ι,_,n,_,V,a,y,adm,lo⟩
    exact ⟨A,inferInstance,inferInstance,H,i,J,hp,hr,L,inferInstance,inferInstance,ι,
      inferInstance,n,inferInstance,V,a,y,adm,adm.height,_,fun l j => y j l,
      fun _ _ e => funext e,lo⟩

#print axioms full
#print axioms coarsen
#print axioms all_iff
#print axioms unbounded_iff
#print axioms compatible
end PrimeOrb.Compare


/-!
# The same inequality, with a variable floor

Depth zero of Horizon.test supplies a deterministic observation on the
very tuple in the original gain. Its price is a lower bound. The upper
bound uses the tuple itself. The proof retains the order of choices of
complexity, threshold and scale in OpenAI math, Comparison/Gain, revision
0a7d702ba75db81ba09de7600adeefcd637588c1 (Apache-2.0).
-/
noncomputable section
namespace PrimeOrb.Compare
open Filter Real NumberField FieldTarget OrbArithmetic
open OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis
open Primes Activation Activation.High Activation.Extraction Activation.LowSensors
open scoped Topology Classical
set_option linter.concreteInstances false
set_option maxRecDepth 6000
set_option maxHeartbeats 1250000
variable {K : Type} [Field K] [NumberField K] {Q : DigitPrime K} {P : ScaleParams}
variable {G : ColdPrice K} {J : ColdPrice (ZMod Q.q)} {C : ℕ} {E T : ℝ}
open OrbArithmetic.Windows
open OrbArithmetic.Cylinders (A277)
attribute [local instance] Cylinders.p277

theorem horizon (Q : DigitPrime K) (hq : 1000000 ≤ Q.q)
    (G : ColdPrice K) (J : ColdPrice (ZMod Q.q)) :
    ∃ C : ℕ, ∀ T : ℝ, ∀ᶠ z in Varying.horizon Q.q,
      AtGain Q z.2 G J C T := by
  obtain ⟨C,h⟩ := Horizon.test Q hq G J
  refine ⟨C,fun T => ?_⟩
  obtain ⟨b,_,late⟩ := h 0 T
  filter_upwards [late] with z trials
  obtain ⟨n,hn,L,_,_,ι,_,V,a,y,adm,_,_,expensive⟩ := trials.exists
  have : NeZero n := ⟨hn.ne'⟩
  let k := 3^(0+1)*b
  let p := Thin.fixed k 0 le_rfl
  let e := Signed.pack 0 k
  let t : Single.Picks 0 k n := fun _ _ _ => Single.base 0
  refine ⟨L,inferInstance,inferInstance,ι,inferInstance,n,inferInstance,V,a,y,adm,?_⟩
  exact (expensive A277 e t).trans (coarsen
    (Single.first A277 e t ∘ Radix.tuple p k Q z.2.m y)
    (fun _ _ h => congrArg (Single.first A277 e t)
      (funext fun j => congrArg (Radix.decode p k Q z.2.m) (h j))))

/-- C is independent even of the scale parameters. -/
theorem simultaneous (Q : DigitPrime K) (hq : 1000000 ≤ Q.q)
    (G : ColdPrice K) (J : ColdPrice (ZMod Q.q)) :
    ∃ C : ℕ, ∀ T : ℝ, ∀ sa : ScaleParams, ∀ᶠ s in Scale.large Q.q sa,
      AtGain Q s G J C T := by
  obtain ⟨C,h⟩ := horizon Q hq G J
  refine ⟨C,fun T sa => ?_⟩
  obtain ⟨B,D,cut⟩ := Varying.cutoff (h T)
  have ev := ((isLittleO_pow_log_id_atTop (n := D)).const_mul_left
    ((sa.J:ℝ)^D)).bound one_pos
  filter_upwards [Scale.tendsto_b.eventually (eventually_ge_atTop B),
    Scale.tendsto_b_real.eventually ev] with s hb hd
  apply cut s hb
  rw [s.m_eq,Nat.cast_pow,log_pow,mul_pow]
  simpa [Real.norm_eq_abs] using (le_abs_self _).trans hd

theorem lower : GainLowerBound := by
  intro K _ _ Q hq P G J
  obtain ⟨C,h⟩ := simultaneous Q hq G J
  exact ⟨C,fun T => h T P⟩

theorem six (Q : DigitPrime K) (hq : 1000000 ≤ Q.q)
    (G : ColdPrice K) (J : ColdPrice (ZMod Q.q)) :
    ∃ C : ℕ, ∀ P : ScaleParams, ∀ᶠ s in Scale.large Q.q P, AtGain Q s G J C 6 := by
  obtain ⟨C,h⟩ := simultaneous Q hq G J
  exact ⟨C,h 6⟩

section
variable [IsGalois ℚ K]

/-- No prices are chosen here. The bound holds simultaneously for every
compatible pair, every direction and every admissible full tuple. -/
theorem upper (Q : DigitPrime K) (P : ScaleParams) (C : ℕ)
    {α : ℝ} (ha : 0 < α) (cap : α < P.c^2 / Module.finrank ℚ K) :
    ∀ᶠ s in Scale.large Q.q P, ∀ g : Gal(K/ℚ), s.Excess g →
      ∀ {A : Type} [Field A] [IsAlgClosed A] (H : ColdPrice A) (i : K →+* A),
        H.ProductFormulaAt i →
        ∀ (J : ColdPrice (ZMod Q.q)), IsReduction (H.global i) Q.res J →
        ∀ {L : Type} [Finite L] [Nonempty L] {ι : Type} [Fintype ι] {n : ℕ} [NeZero n]
          {V : View Plane L} {a : ι → Low Q L} {y : Fin n → L → 𝓞 K},
          Admissible Q s C V a y → gain (H.restrict i) J V a y ≤ (s.m : ℝ)^(-α) := by
  filter_upwards [Points.analytic_joint Q P C ha cap] with s ub
  intro g he A _ _ H i hp J hr L _ _ ι _ n _ V a y adm
  exact ub g he H i hp adm J hr (fun l j => y j l) (fun _ _ h => funext h)

/-- The required floor can itself go to zero. No base cutoff is needed
on the arithmetic side. Both prices may be chosen after seeing the scale. -/
theorem fading {β : ℝ} (hb : 0 ≤ β) (limit : β < P.c^2 / Module.finrank ℚ K)
    (h : ∀ᶠ s in Scale.large Q.q P,
      ∃ (A : Type) (_ : Field A) (_ : IsAlgClosed A) (H : ColdPrice A) (i : K →+* A)
        (J : ColdPrice (ZMod Q.q)), H.ProductFormulaAt i ∧ IsReduction (H.global i) Q.res J ∧
          AtGain Q s (H.restrict i) J C ((s.m:ℝ)^(-β))) :
    ∀ᶠ s in Scale.large Q.q P, ∀ g : Gal(K/ℚ), ¬ s.Excess g := by
  obtain ⟨α,ba,cap⟩ := exists_between limit
  have m : Tendsto (fun s : Scale Q.q P => (s.m : ℝ)) (Scale.large Q.q P) atTop :=
    Scale.tendsto_m_real
  filter_upwards [h,upper Q P C (hb.trans_lt ba) cap,
    m.eventually (eventually_gt_atTop (1:ℝ))] with s low ub hm
  obtain ⟨A,_,_,H,i,J,hp,hr,L,_,_,ι,_,n,_,V,a,y,adm,bot⟩ := low
  intro g he
  exact (Real.rpow_lt_rpow_of_exponent_lt hm (neg_lt_neg ba)).not_ge
    (bot.trans (ub g he H i hp J hr adm))

theorem diminishing_test {β : ℝ} (hb : 0 ≤ β) (limit : β < P.c^2 / Module.finrank ℚ K)
    (h : ∀ᶠ s in Scale.large Q.q P,
      Horizon.PriceTest Q s C (C * √(log s.m)) ((s.m:ℝ)^(-β))) :
    ∀ᶠ s in Scale.large Q.q P, ∀ g : Gal(K/ℚ), ¬ s.Excess g :=
  fading (C := C) hb limit (h.mono fun _ hs => (compatible ..).mp hs)

theorem exclude (Q : DigitPrime K) (hq : 1000000 ≤ Q.q) (P : ScaleParams)
    {A : Type} [Field A] [IsAlgClosed A] (H : ColdPrice A) (i : K →+* A)
    (hp : H.ProductFormulaAt i) (J : ColdPrice (ZMod Q.q))
    (hr : IsReduction (H.global i) Q.res J) :
    ∀ᶠ s in Scale.large Q.q P, ∀ g : Gal(K/ℚ), ¬ s.Excess g := by
  obtain ⟨C,h⟩ := simultaneous Q hq (H.restrict i) J
  have hd : 0 < Module.finrank ℚ K := Module.finrank_pos
  have hc := P.c_pos
  apply fading (C := C) (β := 0) le_rfl (by positivity)
  filter_upwards [h 1 P] with s low
  exact ⟨A,inferInstance,inferInstance,H,i,J,hp,hr,by simpa using low⟩
end

/-- A sufficient input is the original pair type, with its proof removed. -/
theorem from_pair (supply : type_of% (@_root_.OrbArithmetic.price_pair)) :
    _root_.ExtendedRiemannHypothesis.Statement := by
  apply FieldTarget.Recovery.conclusion
  apply FieldTarget.Recovery.line
  apply PriceBridge.to_control
  intro K _ _ _ Q hq P
  obtain ⟨H,i,J,hp,hr⟩ := supply Q
  exact exclude Q hq P H i hp J hr

#print axioms horizon
#print axioms simultaneous
#print axioms lower
#print axioms six
#print axioms upper
#print axioms fading
#print axioms diminishing_test
#print axioms exclude
#print axioms from_pair
end PrimeOrb.Compare
end


/-!
# The exact length and the endpoint exponent

The extraction temperature can vary after the output is fixed. Passing
to the limit removes its whole fee. The estimates retain the measured log
length rather than replacing it at the outset by its regularity guarantee.
-/
noncomputable section
namespace PrimeOrb.Compare
open Filter Real NumberField FieldTarget OrbArithmetic
open OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis
open Primes Activation Activation.High Activation.Extraction Activation.LowSensors
open scoped Topology Classical
set_option linter.concreteInstances false
set_option maxRecDepth 6000
set_option maxHeartbeats 1250000
variable {K : Type} [Field K] [NumberField K] {Q : DigitPrime K} {P : ScaleParams}
variable {G : ColdPrice K} {J : ColdPrice (ZMod Q.q)} {C : ℕ} {E T : ℝ}
open OrbArithmetic.Windows OrbArithmetic.Points
attribute [local instance] Mask.law LocalData.envelope Sensors.law Gain.law readKnowledge
variable {q d : ℕ} {s : Scale q P} {x : ℝ}

theorem remove_fee {m b τ : ℝ}
    (h : ∀ t : ℝ, 1 ≤ t →
      x ≤ 1/m + 1/b^39 + 3/2*exp (-τ) + 5*exp (-t) + 1/50*exp (-t)) :
    x ≤ 1/m + 1/b^39 + 3/2*exp (-τ) := by
  have ev := (eventually_ge_atTop (1:ℝ)).mono h
  have lim := tendsto_exp_neg_atTop_nhds_zero
  have bound := ge_of_tendsto
    ((tendsto_const_nhds.add (lim.const_mul 5)).add (lim.const_mul (1/50))) ev
  simpa using bound

def tariff {q : ℕ} {P : ScaleParams} (s : Scale q P) (d : ℕ) (E : ℝ) :=
  1/(s.m:ℝ) + 1/(s.b:ℝ)^39 + 3/2 * exp (-slack s d E)

theorem residual (hd : 0 < d) (he : 0 ≤ E) (s : Scale q P) :
    tariff s d E ≤ (3/2 + 2/(s.b:ℝ)^37)*exp (-slack s d E) := by
  have bp : (0:ℝ) < s.b := by exact_mod_cast s.b_pos
  have hb : (1:ℝ) ≤ s.b := by exact_mod_cast s.b_pos
  have hm : (s.b:ℝ)^39 ≤ s.m := by
    rw [s.m_eq,Nat.cast_pow]
    exact pow_le_pow_right₀ hb (by have := P.J_large; omega)
  have hv : 1/(s.m:ℝ) ≤ 1/(s.b:ℝ)^39 :=
    one_div_le_one_div_of_le (by positivity) hm
  have h : 1/(s.b:ℝ)^2 ≤ exp (-slack s d E) := by
    rw [exp_neg,← one_div (exp _)]
    apply one_div_le_one_div_of_le (exp_pos _)
    rw [← le_log_iff_exp_le (by positivity),log_pow]
    norm_num
    exact slack_le hd he
  have scale : 2/(s.b:ℝ)^37*(1/(s.b:ℝ)^2) = 2/(s.b:ℝ)^39 := by
    field_simp
  have hc := mul_le_mul_of_nonneg_left h (show (0:ℝ) ≤ 2/(s.b:ℝ)^37 by positivity)
  rw [scale,show 2/(s.b:ℝ)^39 = 1/(s.b:ℝ)^39 + 1/(s.b:ℝ)^39 by ring] at hc
  unfold tariff
  rw [add_mul]
  linarith only [hv,hc]

theorem by_length (s : Scale q P) (d : ℕ) (E : ℝ) :
    exp (-slack s d E) ≤ exp (E + 4*d + 13) * (s.m:ℝ)^(-(P.c^2/d)) := by
  have b := div_le_div_of_nonneg_right (length_lower s) (Nat.cast_nonneg d : (0:ℝ) ≤ _)
  rw [mul_div_right_comm] at b
  rw [Real.rpow_def_of_pos (by exact_mod_cast s.m_pos : 0 < (s.m:ℝ)),← exp_add]
  apply exp_le_exp.mpr
  unfold slack
  linarith only [b]

variable [IsGalois ℚ K]

/-- Uniform in the overhead E. The threshold can be as low as the
measured demand. Here the standard excess supplies b, which suffices. -/
theorem measured (Q : DigitPrime K) (P : ScaleParams) (C : ℕ) :
    ∀ᶠ s in Scale.large Q.q P, ∀ g : Gal(K/ℚ), s.Excess g →
      ∀ {A : Type} [Field A] [IsAlgClosed A] (H : ColdPrice A) (i : K →+* A),
        H.ProductFormulaAt i →
        ∀ (J : ColdPrice (ZMod Q.q)), IsReduction (H.global i) Q.res J →
        ∀ {L : Type} [Finite L] [Nonempty L] {ι : Type} [Fintype ι] {n : ℕ} [NeZero n]
          {V : View Plane L} {a : ι → Low Q L} {y : Fin n → L → 𝓞 K},
          Admissible Q s C V a y → ∀ E : ℝ, 0 ≤ E →
          0 ≤ slack s (Module.finrank ℚ K) E →
          (∀ j l, WidthLE (y j l) (s.m * Q.c + E)) →
          gain (H.restrict i) J V a y ≤ tariff s (Module.finrank ℚ K) E := by
  have hd : 0 < Module.finrank ℚ K := Module.finrank_pos
  filter_upwards [ready Q P (C+1), demand_fits Q.q P hd (C+1)] with s ok fits
  intro g high A _ _ H i hPF J hred L _ _ ι _ n _ V a y adm E he hs narrow
  unfold tariff
  apply remove_fee
  intro t ht
  obtain ⟨w⟩ := analytic_area Q (j := 1) ok g he hs
    ((area_debit ok.tall hd he hs).trans fits)
    (by rw [slack_exact s hd]; exact band_volume high) H i hPF adm narrow t ht
  have ub := w.joint hred (fun l j => y j l) (fun _ _ h => funext h)
  rw [priceBound,pow_one] at ub
  exact ub

/-- An explicit finite error, with the endpoint exponent and fixed width offset. -/
theorem endpoint (Q : DigitPrime K) (P : ScaleParams) (C : ℕ) (E : ℝ) (he : 0 ≤ E) :
    ∀ᶠ s in Scale.large Q.q P, ∀ g : Gal(K/ℚ), s.Excess g →
      ∀ {A : Type} [Field A] [IsAlgClosed A] (H : ColdPrice A) (i : K →+* A),
        H.ProductFormulaAt i →
        ∀ (J : ColdPrice (ZMod Q.q)), IsReduction (H.global i) Q.res J →
        ∀ {L : Type} [Finite L] [Nonempty L] {ι : Type} [Fintype ι] {n : ℕ} [NeZero n]
          {V : View Plane L} {a : ι → Low Q L} {y : Fin n → L → 𝓞 K},
          Admissible Q s C V a y →
          (∀ j l, WidthLE (y j l) (s.m * Q.c + E)) →
          gain (H.restrict i) J V a y ≤
            (3/2 + 2/(s.b:ℝ)^37) * exp (E + 4*(Module.finrank ℚ K:ℝ) + 13) *
              (s.m:ℝ)^(-(P.c^2/Module.finrank ℚ K)) := by
  let d := Module.finrank ℚ K
  have hd : 0 < d := Module.finrank_pos
  have hc := P.c_pos
  have hpos : 0 < P.c^2/(d:ℝ) := by positivity
  have m : Tendsto (fun s : Scale Q.q P => (s.m : ℝ)) (Scale.large Q.q P) atTop :=
    Scale.tendsto_m_real
  have late := (tendsto_log_atTop.comp m).eventually
    (eventually_ge_atTop ((E + 4*d + 13)/(P.c^2/d)))
  filter_upwards [measured Q P C, late] with s ub size
  intro g high A _ _ H i hPF J hred L _ _ ι _ n _ V a y adm narrow
  have bound := (div_le_iff₀ hpos).mp (show (E + 4*d + 13)/(P.c^2/d) ≤ log s.m from size)
  have len := div_le_div_of_nonneg_right (length_lower s) (Nat.cast_nonneg d : (0:ℝ) ≤ _)
  rw [mul_div_right_comm] at len
  have hs : 0 ≤ slack s d E := by unfold slack; linarith only [bound,len]
  refine (ub g high H i hPF J hred adm E he hs narrow).trans ((residual hd he s).trans ?_)
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (by_length s d E) (by positivity)

#print axioms remove_fee
#print axioms residual
#print axioms by_length
#print axioms measured
#print axioms endpoint
end PrimeOrb.Compare
end


/-!
# Reconnect the original interfaces and mark both price inputs

ArithmeticTarget retains the body of ArithmeticBound from OpenAI math,
ExtendedRiemannHypothesis/Activation/Statement.lean at revision
0a7d702ba75db81ba09de7600adeefcd637588c1 (Apache-2.0).
We use a local name to avoid a collision if the original is imported.
The comparison proofs do not appeal to the original bound.
-/
noncomputable section
namespace PrimeOrb.Compare
open Filter Real NumberField FieldTarget OrbArithmetic
open OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis
open Primes Activation Activation.High Activation.Extraction Activation.LowSensors
open scoped Topology Classical
set_option linter.concreteInstances false
set_option maxRecDepth 6000
set_option maxHeartbeats 1250000
variable {K : Type} [Field K] [NumberField K] {Q : DigitPrime K} {P : ScaleParams}
variable {G : ColdPrice K} {J : ColdPrice (ZMod Q.q)} {C : ℕ} {E T : ℝ}

def ArithmeticTarget : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [IsGalois ℚ K] (_ : Chebotarev K)
    (Q : DigitPrime K),
    ∃ (H : ColdPrice K) (J : ColdPrice (ZMod Q.q)),
    ∀ (sa : ScaleParams) (g : Gal(K/ℚ)) (C : ℕ),
    ∃ B : ℝ, ∀ᶠ s in Scale.large Q.q sa, s.Excess g →
    ∀ {E : Type} [Finite E] [Nonempty E] {ι : Type} [Fintype ι] {n : ℕ} [NeZero n]
      {V : View Plane E} {lows : ι → Low Q E} {y : Fin n → E → 𝓞 K},
      Admissible Q s C V lows y →
      gain H J V lows y ≤ B

/-- Every positive constant works as the cap for one common pair.
The caller supplies the pair. No extra distributional premise is required. -/
theorem any_cap [IsGalois ℚ K] (Q : DigitPrime K)
    {A : Type} [Field A] [IsAlgClosed A] (H : ColdPrice A) (i : K →+* A)
    (hp : H.ProductFormulaAt i) (J : ColdPrice (ZMod Q.q)) (hr : IsReduction (H.global i) Q.res J)
    (P : ScaleParams) (C : ℕ) {B : ℝ} (hb : 0 < B) :
    ∀ᶠ s in Scale.large Q.q P, ∀ g : Gal(K/ℚ), s.Excess g →
    ∀ {E : Type} [Finite E] [Nonempty E] {ι : Type} [Fintype ι] {n : ℕ} [NeZero n]
      {V : View Plane E} {lows : ι → Low Q E} {y : Fin n → E → 𝓞 K},
      Admissible Q s C V lows y → gain (H.restrict i) J V lows y < B := by
  have hd : 0 < Module.finrank ℚ K := Module.finrank_pos
  have hc := P.c_pos
  have pos : 0 < P.c^2/Module.finrank ℚ K := by positivity
  have m : Tendsto (fun s : Scale Q.q P => (s.m : ℝ)) (Scale.large Q.q P) atTop :=
    Scale.tendsto_m_real
  have small := (tendsto_rpow_neg_atTop (half_pos pos)).comp m
  filter_upwards [upper Q P C (half_pos pos) (half_lt_self pos),
    small.eventually (gt_mem_nhds hb)] with s u h
  intro g he E _ _ ι _ n _ V a y adm
  exact (u g he H i hp J hr adm).trans_lt h

theorem restore (supply : type_of% (@_root_.OrbArithmetic.price_pair)) : ArithmeticTarget := by
  intro K _ _ _ _ Q
  obtain ⟨H,i,J,hp,hr⟩ := supply Q
  refine ⟨H.restrict i,J,fun sa g C => ⟨1,?_⟩⟩
  filter_upwards [any_cap Q H i hp J hr sa C one_pos] with s u
  intro he E _ _ ι _ n _ V a y adm
  exact (u g he adm).le
end PrimeOrb.Compare

namespace PrimeOrb.Four
open FieldTarget FieldTarget.AxisTables
open OAI.NumberTheory.Transcendence.Schanuel.TensorPrice

theorem arithmetic (w : Witness) : PrimeOrb.Compare.ArithmeticTarget :=
  PrimeOrb.Compare.restore (pair w)

theorem statement (w : Witness) : _root_.ExtendedRiemannHypothesis.Statement :=
  PrimeOrb.Compare.from_pair (pair w)

theorem of_order_failure (h : Failure) : _root_.ExtendedRiemannHypothesis.Statement :=
  statement (of_failure h)

theorem of_span_failure (h : ¬ AsymptoticSpan (cross 1).obj stock) :
    _root_.ExtendedRiemannHypothesis.Statement :=
  of_order_failure (fun order => h (order.buy rfl))

/-- Mark the historical supplier in a separate declaration. -/
theorem supported_failure : Failure :=
  fun order => RootedPrice.cannot_buy OrbMatrixInput.matrix_obstruction (order.buy rfl)

theorem supported_square : Square := failure_iff_square.mp supported_failure

theorem supported : _root_.ExtendedRiemannHypothesis.Statement :=
  of_order_failure supported_failure

end PrimeOrb.Four
end

#print axioms PrimeOrb.Compare.any_cap
#print axioms PrimeOrb.Compare.restore
#print axioms PrimeOrb.Four.arithmetic
#print axioms PrimeOrb.Four.statement
#print axioms PrimeOrb.Four.of_order_failure
#print axioms PrimeOrb.Four.of_span_failure
#print axioms PrimeOrb.Four.supported_failure
#print axioms PrimeOrb.Four.supported_square
#print axioms PrimeOrb.Four.supported


/-!
# A finite schedule of patch widths and separator areas

The schedule and compression arguments below are adapted from OpenAI
math, Tensor/Diagonal/GrammarStep.lean, revision
0a7d702ba75db81ba09de7600adeefcd637588c1 (Apache-2.0), with the project's
Lean 4.37 changes. The proof reuses the original stage, local catalogue,
bounds and terminal invariant. Only the current round may ask for a patch
or a separator. The numerical hypotheses are eventually available before
either finite list is supplied.
-/

noncomputable section
namespace PrimeOrb.Schedule
open Filter OAI.NumberTheory.Transcendence.Tensor.Diagonal
open Grammar Grammar.Params
set_option linter.concreteInstances false
set_option maxHeartbeats 1500000
set_option maxRecDepth 6500

variable (p : Params)

structure Rounds (m z t : ℕ) (s : Scale) (e : ℕ) : Prop where
  shrink : p.a = 2^(m+1)
  reserve : 4*p.a*p.K ≤ s.B 1
  initial : s.B m * 2^(s.B t) ≤ 2^(s.B (t+1))
  basic : 12*p.K ≤ s.B (t+1)
  buffer : p.buffer (width t s s.T) ≤ s.B (t+50)
  depth : p.depth (width t s s.T) (p.quota z s 0) ≤ s.D
  labels :
    overhead p.K e (area m s s.T) (p.cap t s s.T) (dim s.T) ≤ 2^(s.B (t+1))
  patch (r : ℕ) : r < s.T → p.CanPatch (width t s r)
  dimensions : dim s.T ≤ s.B 1
  final_width : (p.K+1) * width t s s.T + 3 ≤ s.B (t+14)
  final_cap : p.cap t s s.T ≤ 2^(s.B 1)

variable (m z t : ℕ) (s : Scale)

namespace Rounds

variable {p m z t s} {e : ℕ} (π : Rounds p m z t s e)
include π

theorem quota_drop {r} (hr : r < s.T) :
    p.quota z s (r+1) < p.quota z s r := by
  have ha : 1 < p.a := by rw [π.shrink]; exact Nat.one_lt_two_pow (by omega)
  rw [quota_step p z s hr]
  simpa using Nat.mul_lt_mul_of_pos_right ha (p.quota_pos z s (r+1))

theorem quota_start : terminals z s * s.B m ≤ p.quota z s 0 := by
  rw [quota, Nat.sub_zero, π.shrink, ← pow_mul, ← s.B_eq, mul_left_comm]
  apply Nat.mul_le_mul_left
  rw [← s.B_add]
  exact s.B_mono (by omega)

theorem terminals_le_quota (r) : 4*p.a*p.K * terminals z s ≤ p.quota z s r := by
  rw [mul_comm]
  exact (Nat.mul_le_mul_left _ π.reserve).trans
    (Nat.le_mul_of_pos_left _ (Nat.pow_pos p.apos))

theorem basic_width (r) : 12*p.K ≤ width t s r :=
  π.basic.trans (start_width t s r)

theorem buffer_le_cap {r} (hr : r ≤ s.T) :
    p.buffer (width t s r) ≤ p.cap t s r := by
  have h : s.B (t+50) ≤ p.cap t s r := by
    simpa [cap] using p.cap_mono t s (Nat.zero_le r)
  refine le_trans ?_ (π.buffer.trans h)
  unfold Params.buffer patchBits
  gcongr
  exact width_mono _ _ hr

theorem labels_ok {r d} (hr : r ≤ s.T) (hd : d ≤ dim r) :
    overhead p.K e (area m s r) (p.cap t s r) d ≤ 2^(width t s r) :=
  (overhead_mono (area_mono _ _ hr) (p.cap_mono _ _ hr) (hd.trans (dim_mono hr))).trans
    (π.labels.trans (Nat.pow_le_pow_right (by decide) (start_width _ _ _)))

theorem depth_ok {r} (hr : r ≤ s.T) :
    p.depth (width t s r) (p.quota z s r) ≤ s.D := by
  refine le_trans ?_ π.depth
  unfold Params.depth patchBits
  gcongr
  · exact width_mono _ _ hr
  · exact p.quota_anti _ _ (Nat.zero_le r)

end Rounds

variable {X : Type} {b : X → ℕ}
  (S : ∀ x, Slab (b x))

namespace Rounds

variable {p m z t s S} {e : ℕ} (π : Rounds p m z t s e)
include π

theorem start (hb : ∀ x, 0 < b x) (hs : ∀ x, (S x).Small (s.B m) (s.B t)) :
    Nonempty (p.Stage m z t s S 0) := by
  refine ⟨{
    D := Unit
    dim_le := by simp [dim]
    G := Init.gate
    ok := ⟨fun _ => by simp [Init.gate], fun _ => by simp [Init.gate], rfl, rfl⟩
    U := fun x => Init.kit (S x) (hb x) (hs x)
    well := fun x => ?_
    invariant := ?_
  }⟩
  · simpa [width, area] using
      Init.well (K := p.K) (Z := p.cap t s 0) (S x) (hb x) (hs x) π.initial
  · intro I _ a ha x j hj
    constructor
    · rw [Init.bundle _ _ _ hj]
      exact (Near.refl _).mono (err_nonneg _)
    · exact Init.budgeted _ _ _
        ((Nat.mul_le_mul_right _ ha).trans π.quota_start) (by simp)

theorem advance [HasPanelCert] [HasOpenLift] [SparseGenus]
    {r : ℕ} (hr : r < s.T) (u : p.Stage m z t s S r)
    (hb : ∀ x, b x ≤ area m s r)
    (sep : SepScheme (area m s r) p.rate p.K)
    (hsep : Nat.card sep.alphabet ≤ (area m s r + 2)^e) :
    Nonempty (p.Stage m z t s S (r+1)) := by
  have hw := π.basic_width r
  have h4 : 4 ≤ width t s r := by have := p.kpos; omega
  have hpos : 0 < width t s r := by omega
  choose L ref ready using fun x =>
    reset (u.well x) h4 (hb x) sep hsep (π.labels_ok hr.le u.dim_le)
  choose A h using fun x =>
    p.catalog (ready x) (π.patch r hr) u.G
  let refines x := Classical.choice (ref x)
  let := Fintype.ofFinite u.D
  refine ⟨{
    D := Extended u.D
    dim_le := ?_
    G := p.gate (width t s r) (p.quota z s r) u.G
    ok := p.gate_ok u.ok hpos (π.depth_ok hr.le)
    U := fun x => (A x).output.full
    well := ?_
    invariant := ?_
  }⟩
  · rw [extended_card]
    exact (Nat.add_le_add_right u.dim_le 4).trans (by unfold dim; omega)
  · intro x
    unfold width cap area
    rw [pow_succ', pow_succ', pow_succ', mul_assoc, mul_assoc, mul_assoc]
    exact (h x).well hw (π.buffer_le_cap hr.le)
  · intro I _ a ha x j hj
    obtain ⟨hn,hb⟩ := u.invariant a ha x j hj
    have hb' := hb.of_proj (fun i => (refines (a i)).toProj)
    have ht : 4*p.a*p.K * ∑ i, b (a i) ≤ p.quota z s r :=
      (Nat.mul_le_mul_left _ ha).trans (π.terminals_le_quota r)
    have ht' : ∑ i, b (a i) ≤ p.quota z s r :=
      (Nat.le_mul_of_pos_left _ (Nat.mul_pos (Nat.mul_pos (by decide) p.apos) p.kpos)).trans ht
    constructor
    · rw [← Kit.Refines.value (fun i => refines (a i))] at hn
      have drop := π.quota_drop hr
      exact hn.trans_budget (Step.near (fun i => h (a i)) hpos ht' u.ok hb') drop (by omega)
    · rw [ite_eq_right (by omega)]
      exact Step.budgeted (fun i => h (a i)) hpos ht (p.quota_step _ _ hr).le
        (π.depth_ok hr.le)

/-- The record width is a separate output constraint. -/
theorem finish (v : ℕ) (slack : t+14 ≤ v+100) (u : p.Stage m z t s S s.T) :
    Nonempty (Compression s z v S) := by
  refine ⟨{
    D := u.D
    dim := u.dim_le.trans π.dimensions
    costGate := u.G
    slope := u.ok.slope
    limit := u.ok.limit
    kit := fun x => (u.U x).trim
    tiny := fun x => (u.well x).tiny_trim (π.final_width.trans (s.B_mono slack)) π.final_cap
    near := ?_
    bounds := ?_
  }⟩
  · intro I _ a ha x j hj
    rw [Kit.Refines.value (fun i => (u.U (a i)).trimRefines), ← p.quota_end]
    exact (u.invariant a ha x j hj).1
  · intro I _ a ha x j hj c
    change u.G.Accept j (bill c) → _
    intro h
    have hb := (u.invariant a ha x j hj).2
    rw [ite_eq_right s.T_pos.ne', quota_end] at hb
    obtain ⟨hv,hd⟩ := hb.of_proj (fun i => (u.U (a i)).trimRefines.toProj) c h
    exact ⟨(size_le_volume p.qpos c).trans hv, hd, u.ok.nonpos h⟩

theorem compressAs (v : ℕ) (slack : t+14 ≤ v+100) [HasPanelCert] [HasOpenLift] [SparseGenus]
    (sep : ∀ r < s.T, ∃ c : SepScheme (area m s r) p.rate p.K,
      Nat.card c.alphabet ≤ (area m s r + 2)^e)
    (hb : ∀ x, 0 < b x) (hs : ∀ x, (S x).Small (s.B m) (s.B t)) :
    Nonempty (Compression s z v S) := by
  suffices h : ∀ r ≤ s.T, Nonempty (p.Stage m z t s S r) from
    π.finish v slack (Classical.choice (h s.T le_rfl))
  intro r hr
  induction r with
  | zero => exact π.start hb hs
  | succ r ih =>
    obtain ⟨u⟩ := ih (by omega)
    obtain ⟨sp,hsp⟩ := sep r hr
    refine π.advance hr u ?_ sp hsp
    intro x
    calc
      b x ≤ Nat.card (S x).V := by
        simpa using Nat.card_le_card_of_injective _ (S x).panel.root_injective
      _ ≤ s.B m := (hs x).size
      _ ≤ _ := by simpa [area] using area_mono m s (Nat.zero_le r)

theorem compress [HasPanelCert] [HasOpenLift] [SparseGenus]
    (sep : ∀ r < s.T, ∃ c : SepScheme (area m s r) p.rate p.K,
      Nat.card c.alphabet ≤ (area m s r + 2)^e)
    (hb : ∀ x, 0 < b x) (hs : ∀ x, (S x).Small (s.B m) (s.B t)) :
    Nonempty (Compression s z t S) :=
  π.compressAs t (by omega) sep hb hs

end Rounds

/-- Numerical tolerances are eventual. The geometric calls live on a finite schedule. -/
theorem prepare (e : ℕ) (ha : p.a = 2^(m+1)) :
    ∀ᶠ s in large, (∀ r < s.T, p.CanPatch (width t s r)) → Rounds p m z t s e := by
  filter_upwards [large_B (4*p.a*p.K), initial_slack m t, large_B (12*p.K),
    width_slack t ((p.H+p.M)*2) (p.K*p.q^p.K + p.B), depth_slack p z t,
    label_slack p m t e, dim_bound, width_slack t (p.K+1) 3,
    (cap_cost p t).close (by decide)]
    with s hres hini hbasic hbuf hdep hl hdim hwidth hcap calls
  have hb : s.B 1 ≤ s.B (t+1) := s.B_mono (by omega)
  refine ⟨ha,hres,hini,hbasic.trans hb,?_,hdep,
    hl.trans (Nat.pow_le_pow_right (by decide) hb),?_,
    hdim.trans (Cost.below s (by decide)).le,?_,hcap⟩
  · rw [buffer, patchBits, ← mul_assoc]
    exact hbuf.trans (s.B_mono (by omega))
  · exact calls
  · rw [add_comm]
    exact hwidth

end PrimeOrb.Schedule
end
#print axioms PrimeOrb.Schedule.Rounds.advance
#print axioms PrimeOrb.Schedule.Rounds.compressAs
#print axioms PrimeOrb.Schedule.Rounds.compress
#print axioms PrimeOrb.Schedule.prepare


/-!
# Two finite windows of patch requests

The separator parameters are chosen once. The other three shape parameters
then stay fixed across both libraries and every large integer scale.
-/

noncomputable section
namespace PrimeOrb.Schedule
open Filter OAI.NumberTheory.Transcendence.Tensor.Diagonal
open Grammar Grammar.Params
set_option exponentiation.threshold 6100
set_option linter.concreteInstances false
set_option maxHeartbeats 1600000
set_option maxRecDepth 6500

def step (t T r : ℕ) := 1 + 12*r + (t+1)*T

theorem bits (s : Scale) (t r : ℕ) :
    patchBits (width t s r) = 2 ^ step t s.T r := by
  rw [patchBits, width, s.B_eq, show 4096 = (2:ℕ)^12 by decide, ← pow_mul]
  unfold step
  rw [pow_add, pow_add, pow_one, mul_assoc]

def Good (p : Params) (T t : ℕ) : Prop :=
  ∀ r < T, Patch.CanExpand p.K p.M p.L p.H (2 ^ step t T r)

def Separators (p : Params) (e : ℕ) : Prop :=
  ∀ n, ∃ S : SepScheme n p.rate p.K, Nat.card S.alphabet ≤ (n+2)^e

theorem calls (p : Params) (s : Scale) (t : ℕ) (h : Good p s.T t) :
    ∀ r < s.T, p.CanPatch (width t s r) := by
  intro r hr
  rw [CanPatch, bits]
  exact h r hr

theorem simultaneous (p : Params) (e : ℕ) (ha : p.a = 2^(Two.size+1))
    (sep : Separators p e) :
    ∀ᶠ s in large, ¬ (Good p s.T 100 ∧ Good p s.T 10000) := by
  let : HasPanelCert := @HasPanelCert.assemblyStep HasNames.assemblyStep
  let : HasOpenLift := HasOpenLift.assemblyStep
  let : SparseGenus := SparseGenus.assemblyStep
  filter_upwards [prepare p Two.size Two.volumeA 100 e ha,
    prepare p Two.size Recut.recutIndex 10000 e ha] with s readyA readyB both
  have a := readyA (calls _ _ _ both.1)
  have b := readyB (calls _ _ _ both.2)
  have h : 0 < s.arity := (Nat.mul_pos s.L_pos s.n_pos).trans_le (Nat.le_add_left ..)
  exact Two.pointwise s ⟨fun _ small => a.compress
      (fun r _ => sep (area Two.size s r)) (fun _ => h) (fun _ => small),
    fun _ small => b.compress (fun r _ => sep (area Two.size s r))
      Recut.terminals_pos small⟩

theorem eventually_dominated (k : ℕ) : ∀ᶠ T : ℕ in atTop, T ^ k < 2 ^ T := by
  have small := tendsto_pow_const_div_const_pow_of_one_lt k (r := 2) (by norm_num)
  filter_upwards [small.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1))]
    with T h
  have h' : (T:ℝ)^k < 2^T := by
    simpa only [one_mul] using (div_lt_iff₀ (by positivity : (0:ℝ) < 2^T)).mp h
  exact_mod_cast h'

theorem every_scale : ∀ᶠ T : ℕ in atTop, ∃ s : Scale, s.T = T := by
  filter_upwards [eventually_gt_atTop horizon, eventually_dominated horizon] with T hT h''
  exact ⟨⟨T, fun i => 2^(i*T), fun _ => rfl, horizon, le_rfl, hT,
    by simpa only [one_mul] using h''⟩,rfl⟩

def parameters (a : ℕ) (ha : 0 < a) (K M : ℕ) (hk : 0 < K) : Params :=
  ⟨a, K, M, ha, hk⟩

def Fails (p : Params) (T : ℕ) := ¬ (Good p T 100 ∧ Good p T 10000)

theorem windows (a : ℕ) (ha : 0 < a) (hsz : a = 2^(Two.size+1)) : ∃ K, ∃ hk : 0 < K, ∀ M,
    ∀ᶠ T in atTop, Fails (parameters a ha K M hk) T := by
  obtain ⟨K,e,hK,sep⟩ := @HasSeparator.scheme HasSeparator.assemblyStep (12 * a)
  refine ⟨K,hK,fun M => ?_⟩
  have h := simultaneous (parameters a ha K M hK) e hsz sep
  filter_upwards [every_scale, eventually_comap.mp h] with T s hs
  obtain ⟨s,rfl⟩ := s
  exact hs s rfl

/-- Both libraries can draw from the first schedule if it succeeds twice. -/
theorem rescale (p : Params) (T : ℕ) (h : Good p (97*T) 100) :
    Good p T 10000 := by
  intro r hr
  rw [show step 10000 T r = step 100 (97*T) (17*T+r) by unfold step; omega]
  exact h _ (by omega)

theorem single (p : Params) (T : ℕ) (h : Fails p T) :
    ¬ (Good p T 100 ∧ Good p (97*T) 100) :=
  fun q => h ⟨q.1,rescale p T q.2⟩

theorem missed (p : Params) (T : ℕ) (h : Fails p T) :
    ∃ t, (t = 100 ∨ t = 10000) ∧ ∃ r < T,
      ¬ Patch.CanExpand p.K p.M p.L p.H (2 ^ step t T r) := by
  by_contra! hl
  exact h ⟨hl _ (Or.inl rfl),hl _ (Or.inr rfl)⟩

theorem residue (p : Params) (h : ∀ᶠ T in atTop, Fails p T) (a N : ℕ) :
    ∃ k ≥ N, k % 12 = a % 12 ∧ ¬ Patch.CanExpand p.K p.M p.L p.H (2 ^ k) := by
  obtain ⟨b,hb⟩ := eventually_atTop.mp h
  let T := 12 * (N+b+1) + 5 * (a+11)
  obtain ⟨t,ht,r,_,hr⟩ := missed p T (hb _ (by unfold T; omega))
  refine ⟨step t T r,?_,?_,hr⟩ <;> rcases ht with rfl | rfl <;>
    unfold step T <;> omega

theorem exclude (a : ℕ) (ha : 0 < a) (hsz : a = 2^(Two.size+1)) : ¬ PatchRule := by
  intro rule
  obtain ⟨K,hk,h⟩ := windows a ha hsz
  obtain ⟨M,_,hM⟩ := rule K
  let p := parameters a ha K M hk
  obtain ⟨b,hb⟩ := eventually_atTop.mp (hM p.L p.H p.ML (p.ML.trans_le p.LH))
  obtain ⟨k,hk',_,no⟩ := residue p (h M) 0 b
  exact no (hb _ (hk'.trans (Nat.lt_two_pow_self).le))

theorem choose_parameter (n : ℕ) : ∃ a : ℕ, 0 < a ∧ a = 2^n :=
  ⟨_,Nat.pow_pos (by decide : 0 < 2),rfl⟩

theorem not_patch : ¬ PatchRule := by
  obtain ⟨a,ha,hsz⟩ := choose_parameter (Two.size+1)
  exact exclude a ha hsz

theorem no_crossing : NoCrossing :=
  ⟨fun h => not_patch (CrossingImpliesPatch.assemblyStep h)⟩

end PrimeOrb.Schedule
end
#print axioms PrimeOrb.Schedule.simultaneous
#print axioms PrimeOrb.Schedule.every_scale
#print axioms PrimeOrb.Schedule.windows
#print axioms PrimeOrb.Schedule.single
#print axioms PrimeOrb.Schedule.missed
#print axioms PrimeOrb.Schedule.residue
#print axioms PrimeOrb.Schedule.not_patch
#print axioms PrimeOrb.Schedule.no_crossing


/-!
# Reconnect the finite schedule to the arithmetic theorem

This supported route replaces the aggregate matrix input by an explicit
finite schedule argument. It still uses the upstream crossing-to-patch
construction, separator, host, geometry, and the analytic recovery.
-/
noncomputable section
namespace PrimeOrb.Schedule
open FieldTarget

theorem obstruction : RootedPrice.Obstruction :=
  RootedPrice.obstruction no_crossing

theorem failure : Four.Failure :=
  fun h => RootedPrice.cannot_buy obstruction (h.buy rfl)

theorem square : Four.Square :=
  Four.failure_iff_square.mp failure

theorem pair : type_of% (@OrbArithmetic.price_pair) :=
  Four.pair (Four.of_failure failure)

theorem statement : _root_.ExtendedRiemannHypothesis.Statement :=
  Four.of_order_failure failure

end PrimeOrb.Schedule
end

#print axioms PrimeOrb.Schedule.obstruction
#print axioms PrimeOrb.Schedule.failure
#print axioms PrimeOrb.Schedule.square
#print axioms PrimeOrb.Schedule.pair
#print axioms PrimeOrb.Schedule.statement


/-!
# Tight schedules with the original output types

The construction of the second slab and compressed phase adapts
Tensor/Diagonal/PhaseBSlabs and PhaseBOutput, OpenAI math revision
0a7d702ba75db81ba09de7600adeefcd637588c1 (Apache-2.0).
Here the slab and its compressed output use different width indices.
-/

noncomputable section
namespace PrimeOrb.Tight
open Filter OAI.NumberTheory.Transcendence.Tensor.Diagonal
open Grammar Grammar.Params PrimeOrb.Schedule
open private Recut.Starter.codec_fast Recut.Starter.lab_easy
  Recut.Starter.wt_easy Recut.Starter.wt_bound Recut.Starter.compiled_sum
  from OAI.NumberTheory.Transcendence.Tensor.Diagonal.PhaseBSlabs

set_option exponentiation.threshold 6100
set_option linter.concreteInstances false
set_option maxHeartbeats 2100000
set_option maxRecDepth 6500
variable {s : Scale}

theorem slabs (u : Recut.Starter s) :
    ∃ S : (n : Recut.Index s) → Slab (Recut.terminals n),
      (∀ n, (S n).Small (s.B Two.size) (s.B 1002)) ∧
      (∀ j : u.Job, (S j.index).value (u.bits j) = u.factor j) := by
  choose S small value using fun n => (Recut.Starter.codec_fast u n).slab
    ((Recut.Starter.lab_easy u n).mono (Nat.zero_le _)) (Recut.Starter.wt_easy u n) (Recut.Starter.wt_bound u n)
  refine ⟨S, fun n => (small n).mono ?_ (by diag_bound s),
    fun j => (value _ _).trans (Recut.Starter.compiled_sum u j)⟩
  unfold Two.size
  diag_bound s [n.isLt]

def Second (s : Scale) : Prop :=
  ∀ S : (n : Recut.Index s) → Slab (Recut.terminals n),
    (∀ n, (S n).Small (s.B Two.size) (s.B 1002)) →
    Nonempty (Compression s Recut.recutIndex 10000 S)

theorem second (h : Second s) (A : Soup s) (small : A.SmallA) (fast : A.FastA) :
    ∃ B : Soup s, B.SmallB ∧ B.FastB ∧ ∀ x, Near (1/4) (A.val x) (B.val x) := by
  obtain ⟨f⟩ := fast
  let u : Recut.Starter s := ⟨A, small, f⟩
  obtain ⟨S,hs,spec⟩ := slabs u
  obtain ⟨c⟩ := h S hs
  let E : Recut.Stage u := ⟨S,spec,c⟩
  refine ⟨E.output, E.small, E.fast, fun x => ?_⟩
  rw [E.value_eq]
  exact E.value_near x

theorem pointwise (s : Scale) (a : Two.First s) (b : Second s) : False := by
  let : SparseGenus := SparseGenus.assemblyStep
  let : HasMeso := @HasMeso.assemblyStep Graded.Numeric.assemblyStep
  obtain ⟨F,hfast,switch⟩ := Host.assemblyStep s
  obtain ⟨A,small,fast,before⟩ := Two.first a F hfast
  obtain ⟨B,hsize,hrun,after⟩ := second b A small fast
  obtain ⟨x,jump⟩ := switch B hsize hrun
  have h := ((before x).trans (after x)).diag jump
  norm_num at h

theorem simultaneous (p : Params) (e : ℕ) (ha : p.a = 2^(Two.size+1))
    (sep : Separators p e) :
    ∀ᶠ s in large, ¬ (Good p s.T 186 ∧ Good p s.T 1002) := by
  let : HasPanelCert := @HasPanelCert.assemblyStep HasNames.assemblyStep
  let : HasOpenLift := HasOpenLift.assemblyStep
  let : SparseGenus := SparseGenus.assemblyStep
  filter_upwards [prepare p Two.size Two.volumeA 186 e ha,
    prepare p Two.size Recut.recutIndex 1002 e ha] with s readyA readyB both
  have a := readyA (calls _ _ _ both.1)
  have b := readyB (calls _ _ _ both.2)
  have h : 0 < s.arity := (Nat.mul_pos s.L_pos s.n_pos).trans_le (Nat.le_add_left ..)
  exact pointwise s (fun _ small => a.compressAs 100 (by decide)
      (fun r _ => sep (area Two.size s r)) (fun _ => h) (fun _ => small.mono le_rfl (s.B_mono (by decide))))
    (fun _ small => b.compressAs 10000 (by decide) (fun r _ => sep (area Two.size s r))
      Recut.terminals_pos small)

def Fails (p : Params) (T : ℕ) := ¬ (Good p T 186 ∧ Good p T 1002)

theorem windows (a : ℕ) (ha : 0 < a) (hsz : a = 2^(Two.size+1)) : ∃ K, ∃ hk : 0 < K, ∀ M,
    ∀ᶠ T in atTop, Fails (parameters a ha K M hk) T := by
  obtain ⟨K,e,hK,sep⟩ := @HasSeparator.scheme HasSeparator.assemblyStep (12 * a)
  refine ⟨K,hK,fun M => ?_⟩
  have h := simultaneous (parameters a ha K M hK) e hsz sep
  filter_upwards [every_scale, eventually_comap.mp h] with T s hs
  obtain ⟨s,rfl⟩ := s
  exact hs s rfl

theorem missed (p : Params) (T : ℕ) (h : Fails p T) :
    ∃ t, (t = 186 ∨ t = 1002) ∧ ∃ r < T,
      ¬ Patch.CanExpand p.K p.M p.L p.H (2 ^ step t T r) := by
  by_contra! hl
  exact h ⟨hl _ (Or.inl rfl),hl _ (Or.inr rfl)⟩

theorem bounded (p : Params) (T : ℕ) (h : Fails p T) :
    ∃ k, 187*T+1 ≤ k ∧ k ≤ 1015*T ∧ k % 12 = (1+7*T) % 12 ∧
      ¬ Patch.CanExpand p.K p.M p.L p.H (2^k) := by
  obtain ⟨t,ht,r,hr,no⟩ := missed p T h
  refine ⟨step t T r,?_,?_,?_,no⟩ <;> rcases ht with rfl | rfl <;> unfold step <;> omega

end PrimeOrb.Tight
end
#print axioms PrimeOrb.Tight.slabs
#print axioms PrimeOrb.Tight.pointwise
#print axioms PrimeOrb.Tight.simultaneous
#print axioms PrimeOrb.Tight.windows
#print axioms PrimeOrb.Tight.bounded


/-!
# Short integer tests on the cylinder

Keep the cyclic order of the four external letters. The two sums below
take values in the integers. The decoder reads the crossed diagonal.
The local table format comes from OpenAI math, Tensor/Diagonal/PatchCrossing,
Apache-2.0, revision 0a7d702ba75db81ba09de7600adeefcd637588c1.
-/
noncomputable section
open Finset Filter
open OAI.NumberTheory.Transcendence.Tensor.Diagonal.Crossing
open scoped Classical

namespace FieldTarget.CylinderTest
open AxisTables


abbrev Pair (w : ℕ) := Label w × Label w
abbrev Quad (w : ℕ) := Pair w × Pair w

variable {w r C : ℕ}

def target (x : Quad w) : ℤ := if x.1.1 = x.2.1 ∧ x.1.2 = x.2.2 then 1 else 0

def read (t : Term w) (x : Quad w) : ℤ :=
  t.contract x.1.1 x.1.2 x.2.1 x.2.2

theorem read_bound (t : Term w) (h : Binary t) (x : Quad w) :
    |read t x| ≤ 2 ^ (2*w) :=
  column_bound h ((x.1.1,x.2.1),(x.1.2,x.2.2))

theorem card_pair (w : ℕ) : Fintype.card (Pair w) = 2 ^ (2*w) := by
  simp [Pair, Label, two_mul, pow_add]

theorem card_quad (w : ℕ) : Fintype.card (Quad w) = 2 ^ (4*w) := by
  rw [show 4*w = 2*w+2*w by omega, pow_add]
  simp [Quad, Pair, Label, two_mul, pow_add]

/-- A signed combination of input rows annihilates all local tables
while its sum over the crossed diagonal survives. -/
def Separates (C : ℕ) (t : Fin r → Term w) : Prop :=
  ∃ f : Quad w → ℤ, (∀ x, |f x| ≤ 2^(C*w)) ∧
    (∀ j, ∑ x, f x * read (t j) x = 0) ∧ ∑ x, f x * target x ≠ 0

def Tests (C D w : ℕ) : Prop :=
  ∀ (r : ℕ) (t : Fin r → Term w), r ≤ 2^(w/D) →
    (∀ j, Binary (t j)) → Separates C t

def Separation : Prop :=
  ∃ C D : ℕ, 0 < D ∧ ∃ᶠ w : ℕ in atTop, Tests C D w

theorem larger {B : ℕ} {t : Fin r → Term w} (h : Separates C t) (hB : C ≤ B) :
    Separates B t := by
  obtain ⟨f,hf,hz,hn⟩ := h
  exact ⟨f,fun x => (hf x).trans (pow_le_pow_right₀ (by norm_num)
    (Nat.mul_le_mul_right _ hB)),hz,hn⟩

end FieldTarget.CylinderTest
end

#print axioms FieldTarget.CylinderTest.larger


/-!
# An exact integer formulation of the cylinder obstruction

Comparison copy of verification/cylinder-crossing/CylinderSeparation.lean.
The last simplification of fit splits on the equality itself to accommodate
different decidable equality instances in the joined imports. Statements
and the remaining proofs are unchanged.

The forward implication uses the project's simultaneous-residue theorem.
In the reverse direction, a short integer test makes the approximation
error less than one and keeps the entire signed reading below the modulus.
-/
noncomputable section
open Finset Filter
open OAI.NumberTheory.Transcendence.Tensor.Diagonal.Crossing
open scoped Classical

namespace FieldTarget.CylinderTest
open AxisTables


variable {w r A D C : ℕ}

/-- A list that no short integer test separates gives a fit for every
injective code through the same crossing identity. -/
theorem fit (hw : 0 < w) (h : ¬ Tests (2*A+3) D w) :
    RootedPrice.Fit A D w := by
  unfold Tests at h
  push Not at h
  obtain ⟨r,t,hr,ht,bad⟩ := h
  obtain ⟨c,hc,ok⟩ := AxisResidue.dyadic A w hw (card_quad w) (fun j => read (t j))
    target (fun j => read_bound _ (ht j)) (by
      intro f hf hz
      have zero : ∑ x, f x * target x = 0 := by
        by_contra ne
        exact bad ⟨f,fun x => by exact_mod_cast hf x,fun j => by exact_mod_cast hz j,ne⟩
      exact_mod_cast zero)
  refine ⟨w,CylinderWire.encode,CylinderWire.encode_injective,r,t,c,hr,ht,hc,?_⟩
  intro a b d g
  obtain ⟨z,hz⟩ := ok ((a,b),(d,g))
  refine ⟨z,?_⟩
  rw [CylinderWire.binary]
  by_cases e : a = d ∧ b = g
  · simpa only [target,read,CylinderShop.around,Int.cast_ite,Int.cast_one,Int.cast_zero,ite_eq_left e] using hz
  · simpa only [target,read,CylinderShop.around,Int.cast_ite,Int.cast_one,Int.cast_zero,ite_eq_right e] using hz

theorem tests (hw : 0 < w) (h : ¬ RootedPrice.Fit A D w) : Tests (2*A+3) D w :=
  of_not_not fun hn => h (fit hw hn)

theorem of_block (h : RootedPrice.Obstruction) : Separation := by
  obtain ⟨A,D,hD,late⟩ := h
  refine ⟨2*A+3,D,hD,?_⟩
  exact (late.and_eventually (eventually_gt_atTop 0)).mono fun _ p => tests p.2 p.1

/-- A short integer test survives simultaneous archimedean and modular error.
The coefficients of the approximant can even be arbitrary reals. -/
theorem detect {I J : Type} [Fintype I] [Fintype J] (Y : I → ℤ)
    (W : J → I → ℤ) (f : I → ℤ) (b : J → ℝ) (Q : ℤ)
    (hY : ∀ i, |Y i| ≤ 1) (hw : ∑ i, |f i| < Q)
    (kill : ∀ j, ∑ i, f i * W j i = 0)
    (approx : ∀ i, ∃ z : ℤ, |(Y i : ℝ) - ∑ j, b j * (W j i : ℝ) - Q * (z : ℝ)|
      ≤ (Q : ℝ)⁻¹) : ∑ i, f i * Y i = 0 := by
  choose z hz using approx
  have hQ : 0 < Q := lt_of_le_of_lt (sum_nonneg fun i _ => abs_nonneg _) hw
  have hQ' : (0:ℝ) < Q := by exact_mod_cast hQ
  let s := ∑ i, f i * Y i
  let t := ∑ i, f i * z i
  have hs : |s| < Q := by
    apply lt_of_le_of_lt _ hw
    apply (abs_sum_le_sum_abs ..).trans
    apply sum_le_sum
    intro i _
    rw [abs_mul]
    simpa using mul_le_mul_of_nonneg_left (hY i) (abs_nonneg (f i))
  have vanish : (∑ i, (f i:ℝ) * (∑ j, b j * (W j i : ℝ))) = 0 := by
    simp_rw [mul_sum]
    rw [sum_comm]
    apply sum_eq_zero
    intro j _
    simp_rw [mul_left_comm (↑(f _) : ℝ) (b j)]
    rw [← mul_sum]
    have h : (∑ i, (f i:ℝ) * (W j i:ℝ)) = 0 := by exact_mod_cast kill j
    rw [h,mul_zero]
  let err (i : I) := (Y i:ℝ) - ∑ j, b j * (W j i:ℝ) - Q * (z i:ℝ)
  have eq : ((s - Q*t : ℤ) : ℝ) = ∑ i, (f i:ℝ) * err i := by
    simp only [err,mul_sub,sum_sub_distrib,vanish,sub_zero]
    simp only [s,t,Int.cast_sub,Int.cast_mul,Int.cast_sum,mul_sum]
    apply congrArg (fun u => (∑ i, (f i:ℝ) * (Y i:ℝ)) - u)
    exact sum_congr rfl fun i _ => mul_left_comm _ _ _
  have small : |((s - Q*t : ℤ) : ℝ)| < 1 := by
    rw [eq]
    apply lt_of_le_of_lt (abs_sum_le_sum_abs ..)
    calc
      _ ≤ ∑ i, |(f i:ℝ)| * (Q:ℝ)⁻¹ := by
        apply sum_le_sum
        intro i _
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (hz i) (abs_nonneg _)
      _ < 1 := by
        rw [← sum_mul, mul_inv_lt_iff₀ hQ', one_mul]
        exact_mod_cast hw
  have eqz : s - Q*t = 0 := by
    by_contra ne
    have h : (1 : ℝ) ≤ |((s - Q*t : ℤ) : ℝ)| := by exact_mod_cast Int.one_le_abs ne
    exact (not_lt_of_ge h) small
  by_contra ne
  have nt : t ≠ 0 := by
    intro e
    apply ne
    change s = 0
    simpa only [e,mul_zero,sub_zero] using eqz
  have lo : Q ≤ |s| := by
    rw [sub_eq_zero.mp eqz,abs_mul,abs_of_pos hQ]
    simpa using mul_le_mul_of_nonneg_left (Int.one_le_abs nt) hQ.le
  exact (not_lt_of_ge lo) hs

theorem blocks (hw : 0 < w) (htest : Tests C D w) : ¬ RootedPrice.Fit (C+5) D w := by
  rintro ⟨l,code,inj,r,t,c,hr,ht,_,ok⟩
  obtain ⟨f,hf,hz,ne⟩ := htest r t hr ht
  let E : ℝ := 2 ^ (-((((C+5)+9)*w : ℕ) : ℤ))
  refine ne (detect target (fun j => read (t j)) f (fun j => E * (c j:ℝ))
    (2 ^ ((C+5)*w)) ?_ ?_ hz ?_)
  · intro x
    unfold target
    split <;> norm_num
  · calc
      _ ≤ ∑ _x : Quad w, (2:ℤ)^(C*w) := sum_le_sum fun i _ => hf i
      _ < _ := by
        rw [sum_const,card_univ,card_quad,nsmul_eq_mul]
        push_cast
        rw [← pow_add]
        apply pow_lt_pow_right₀ (by norm_num)
        rw [add_mul]
        omega
  · rintro ⟨⟨a,b⟩,d,g⟩
    obtain ⟨z,h⟩ := ok a b d g
    refine ⟨z,?_⟩
    simpa only [CylinderWire.crossing_eq,inj.eq_iff,read,target,Int.cast_ite,Int.cast_one,
      Int.cast_zero,Int.cast_pow,Int.cast_ofNat,Int.cast_mul,CylinderShop.around,E,mul_assoc] using h

theorem block (h : Separation) : RootedPrice.Obstruction := by
  obtain ⟨C,D,hD,late⟩ := h
  exact ⟨C+5,D,hD,(late.and_eventually (eventually_gt_atTop 0)).mono fun _ p =>
    blocks p.2 p.1⟩

theorem equivalence : Separation ↔ RootedPrice.Obstruction := ⟨block, of_block⟩

end FieldTarget.CylinderTest
end

#print axioms FieldTarget.CylinderTest.fit
#print axioms FieldTarget.CylinderTest.of_block
#print axioms FieldTarget.CylinderTest.detect
#print axioms FieldTarget.CylinderTest.blocks
#print axioms FieldTarget.CylinderTest.block
#print axioms FieldTarget.CylinderTest.equivalence


/-!
# Local integer tests from a failed patch

The finite induction and assembly here adapt PatchStraighten and PatchFinish
in OpenAI math Tensor/Diagonal, revision 0a7d702ba75db81ba09de7600adeefcd637588c1
(Apache-2.0). We use a single width in the entire descent. At each precision
the original pointwise cylinder fit converts the same obstruction to a
local rule with its own height budget.
-/
noncomputable section
namespace PrimeOrb.Descent
open Filter FieldTarget FieldTarget.CylinderTest
open OAI.NumberTheory.Transcendence.Tensor.Diagonal
open Patch Patch.Polygon Crossing
open private Patch.Polygon.Approx.exact_expansion Patch.Piece.masked
  Patch.Piece.Bounds.masked Patch.mask_id Patch.partition_mask Patch.Legal Patch.to_bdy
  from OAI.NumberTheory.Transcendence.Tensor.Diagonal.PatchFinish
set_option linter.concreteInstances false
set_option maxHeartbeats 1600000
set_option maxRecDepth 6500

theorem weaken {K E C D w : ℕ} (hk : K ≤ C) (he : E ≤ D) (pos : 0 < E)
    (bad : ¬ Tests C D w) : ¬ Tests K E w := by
  intro good
  apply bad
  intro r t hr ht
  have h : w / D ≤ w / E := Nat.div_le_div_left he pos
  exact larger (good r t (hr.trans (Nat.pow_le_pow_right (by decide) h)) ht) hk

theorem descend (N J : ℕ) (hJ : 0 < J) (hN : N*N ≤ J) (depth : ℕ) :
    ∀ (C A D : ℕ), 0 < D → ∃ c d : ℕ, 0 < d ∧ ∀ᶠ w in atTop,
      ¬ Tests c d (w/J) →
      ∀ s : ℕ, 0 < s → s ≤ N →
      ∀ P : Polygon N w s, P.Small C → P.energy < depth * (w/J) →
        P.Approx (A*w) (w/D) := by
  induction depth with
  | zero =>
    intro C A D _
    refine ⟨0,1,one_pos,Eventually.of_forall fun w _ s _ _ P _ h => ?_⟩
    simp at h
  | succ depth ih =>
    intro C A D hD
    let R := (C+C+A+1) * (2*J)
    let B := 2*R+9
    obtain ⟨c,d,hd,hchild⟩ := ih (C+4*B+4) (B+A+2) (D*2) (by omega)
    refine ⟨max c (2*R+3),max d (D*2),hd.trans_le (le_max_left ..),?_⟩
    filter_upwards [hchild, eventually_ge_atTop J, eventually_exp (2*C+100) 2 D hD]
      with w smaller ge grows bad
    have child := smaller (weaken (le_max_left ..) (le_max_left ..) hd bad)
    have hw := RootedPrice.local_rule (fit (Nat.div_pos ge hJ)
      (weaken (le_max_right ..) (le_max_right ..) (by omega : 0 < D*2) bad))
    intro s hs hsN P hP hen
    let k := w/J
    have hk : k ≤ w := Nat.div_le_self ..
    have hwpos : 0 < w := hJ.trans_le ge
    by_cases plan : Noncrossing (P.web.Fat k)
    · have hkN : (N*N)*k ≤ w :=
        (Nat.mul_le_mul_right k hN).trans (Nat.mul_div_le ..)
      rw [add_mul] at grows
      have gd : w/D ≤ w := Nat.div_le_self ..
      have save := grows.trans (Nat.pow_le_pow_right (by decide)
        (show w/D ≤ 35*w by omega))
      exact Approx.of_thin (hP.thin hkN hs hsN save plan) hP (by omega)
    obtain ⟨S⟩ := spot plan
    obtain ⟨r,t,hr,ht,test⟩ := hw
    have kd : k/(D*2) ≤ w/(D*2) := Nat.div_le_div_right hk
    refine S.approx hP hk (B := B) (prec := R*k) (m := (B+A+2)*w) (d₂ := w/(D*2))
      t ht ?_ ?_ hr ?_ ?_ ?_
    · intro z
      obtain ⟨v,hv⟩ := test (S.a z) (S.b z) (S.c z) (S.d z)
      refine ⟨(2:ℝ)^((R*k : ℕ) : ℤ) * v, ⟨v,rfl⟩, ?_⟩
      rw [Below,zpow_neg,zpow_natCast,Spot.test]
      push_cast
      by_cases e : S.a z = S.c z ∧ S.b z = S.d z
      · simp only [ite_eq_left e] at hv ⊢
        exact hv
      · simp only [ite_eq_right e] at hv ⊢
        exact hv
    · intro Q hQ drop
      rw [Nat.succ_mul] at hen
      exact child s hs hsN Q hQ (Nat.add_lt_add_iff_right.mp (drop.trans_lt hen))
    · change k/(D*2)+_ ≤ _
      rw [← Nat.div_div_eq_div_mul w] at kd ⊢
      omega
    · calc
        _ ≤ (C+C+A+1)*w := by rw [add_mul,add_mul,add_mul]; omega
        _ ≤ R*k := by
          rw [show R*k = (C+C+A+1)*(2*J*k) from mul_assoc ..]
          exact Nat.mul_le_mul_left _ (div_lower w J hJ ge)
    · change _ + (k/(D*2) + _) ≤ _
      rw [Nat.add_mul (B+A) 2 w, Nat.add_mul B A w]
      have := Nat.mul_le_mul_left B hk
      have := (Nat.div_le_self k (D*2)).trans hk
      omega

theorem straighten (N C A : ℕ) :
    ∃ c d : ℕ, 0 < d ∧ ∀ᶠ w in atTop, ¬ Tests c d (w/(N*N+1)) →
      ∀ s : ℕ, 0 < s → s ≤ N →
      ∀ P : Polygon N w s, P.Small C → P.Approx (A*w) w := by
  let J := N*N+1
  have hJ : 0 < J := Nat.succ_pos _
  let cap := (N*N) * (32 * (N*N))

  obtain ⟨c,d,hd,ih⟩ := descend N J hJ (Nat.le_succ _) (cap*(2*J)+1) C A 1 (by decide)
  refine ⟨c,d,hd,?_⟩
  filter_upwards [ih, eventually_ge_atTop J] with w h hw bad
  intro s hs hsN P hP
  have he : P.energy < (cap*(2*J)+1) * (w/J) := calc
    _ ≤ (N*N) * (32*w*(N*N)) := energy_le P.web hP.load
    _ = cap*w := by unfold cap; ring
    _ ≤ cap*(2*J) * (w/J) := by
      rw [mul_assoc cap]
      exact Nat.mul_le_mul_left _ (div_lower w J hJ hw)
    _ < _ := Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) (Nat.div_pos hw hJ)
  simpa using h bad s hs hsN P hP he

def divisor (K : ℕ) := (4*K)*(4*K)+1

theorem failed_patch (K L H : ℕ) :
    ∃ c d : ℕ, 0 < d ∧ ∀ᶠ w in atTop, ¬ CanExpand K (12000*K+3) L H w →
      Tests c d (w/divisor K) := by
  classical
  let M := 12000*K+3
  obtain ⟨c,d,hd,h⟩ := straighten (4*K) K (L+H)
  refine ⟨c,d,hd,?_⟩
  filter_upwards [h, eventually_ge_atTop 1,
    eventually_exp (2*M) 2 1 (by decide)] with w atWidth hw grow fail
  by_contra bad
  have straight := atWidth bad
  apply fail
  intro V _ hK G r hr s hs leg hinj _
  have hsK := leg_bound hK hinj
  have hm : 12000*K*w+w+2 ≤ M*w := by
    unfold M
    rw [add_mul]
    omega
  obtain ⟨P,hp,pe⟩ := initial hK G r hr leg hinj
  obtain ⟨J,_,u,hc,hu,eq⟩ := Patch.Polygon.Approx.exact_expansion (straight s hs hsK P hp) hp hs hsK hm
  let σ := (Fintype.equivFin J).symm
  refine ⟨_, fun i => Patch.Piece.masked w (u (σ i)), hc.trans ?_, fun i => Patch.Piece.Bounds.masked w (hu _), fun x => ?_⟩
  · rw [Nat.div_one, mul_assoc] at grow
    calc
      _ ≤ 2^w + 2^w := by omega
      _ = 2^(w+1) := by rw [pow_succ, mul_two]
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
  · conv => lhs; rw [← Patch.mask_id w r leg hr]
    simp only [Patch.Piece.masked, Piece.eval, Patch.partition_mask]
    by_cases hx : Patch.Legal w x
    · simp only [ite_eq_left hx]
      obtain ⟨y,rfl⟩ := Patch.to_bdy w x hx
      rw [← pe, eq]
      exact (σ.sum_comp (fun i => (u i).term y)).symm
    · simp [hx]

end PrimeOrb.Descent
end
#print axioms PrimeOrb.Descent.weaken
#print axioms PrimeOrb.Descent.descend
#print axioms PrimeOrb.Descent.straighten
#print axioms PrimeOrb.Descent.failed_patch


/-!
# Spacing of dyadic tests on a prescribed residue class

An elementary transfer of two linear bounds on the binary exponent
to any rational power strictly above their ratio. The starting point
is allowed to depend on that rational power, the divisor, and the
initial threshold. It is uniform in the choice of residue.
-/
namespace PrimeOrb.Spacing
open Filter

set_option maxHeartbeats 1300000

theorem expense {a b X k T J : ℕ}
    (ratio : 1015*b < 187*a)
    (late : 1015*b*4488 + 187*J*a ≤ X)
    (up : 187*T ≤ X + 4488) (bound : k ≤ 1015*T) :
    k*b + J*a ≤ X*a := by
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 187)
  calc
    _ ≤ 187 * (1015*T*b + J*a) :=
      Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.mul_le_mul_right b bound) _)
    _ = 1015*b*(187*T) + 187*J*a := by ring
    _ ≤ 1015*b*(X+4488) + 187*J*a := by
      exact Nat.add_le_add_right (Nat.mul_le_mul_left _ up) _
    _ = 1015*b*X + (1015*b*4488 + 187*J*a) := by ring
    _ ≤ 1015*b*X + X := Nat.add_le_add_left late _
    _ = (1015*b+1)*X := by ring
    _ ≤ 187*a*X := Nat.mul_le_mul_right X ratio
    _ = _ := by ring

theorem power {a b X k Y J : ℕ} (hJ : 0 < J)
    (cost : k*b + J*a ≤ X*a) (floor : 2^X ≤ Y*J) :
    (2^k / J)^b ≤ Y^a := by
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos hJ (n := a))
  calc
    _ ≤ (2^k)^b * (2^J)^a := Nat.mul_le_mul
      (Nat.pow_le_pow_left (Nat.div_le_self _ _) _)
      (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _)
    _ = 2^(k*b+J*a) := by rw [pow_add, pow_mul, pow_mul]
    _ ≤ 2^(X*a) := Nat.pow_le_pow_right (by decide) cost
    _ = (2^X)^a := pow_mul ..
    _ ≤ (Y*J)^a := Nat.pow_le_pow_left floor _
    _ = _ := mul_pow ..

def Frequent (P : ℕ → Prop) : Prop :=
  ∀ᶠ T in atTop, ∃ k, 187*T+1 ≤ k ∧ k ≤ 1015*T ∧ k % 12 = (1+7*T) % 12 ∧ P k

theorem transfer {P : ℕ → Prop} (hits : Frequent P) (J : ℕ) (hJ : 0 < J)
    (a b : ℕ) (ratio : 1015*b < 187*a) :
    ∀ᶠ Y : ℕ in atTop, ∀ c : ℕ, ∃ k, k % 12 = c % 12 ∧ P k ∧
      Y ≤ 2^k / J ∧ (2^k / J)^b ≤ Y^a := by
  obtain ⟨m,hm⟩ := eventually_atTop.mp hits
  let E := 1015*b*4488 + 187*J*a
  filter_upwards [eventually_ge_atTop (2^(187*m+E)), eventually_gt_atTop 0] with Y hY hy c
  let X := Nat.log 2 (Y*J)
  have hx : 187*m+E ≤ X :=
    Nat.le_log_of_pow_le (by decide) (hY.trans (Nat.le_mul_of_pos_right _ hJ))
  let T := 12*(X/2244+1) + (7*(c+11))%12
  have hT : X+1 ≤ 187*T := by unfold T; omega
  have up : 187*T ≤ X+4488 := by unfold T; omega
  obtain ⟨k,lo,hi,res,pk⟩ := hm T (by omega)
  have floor : 2^X ≤ Y*J := Nat.pow_log_le_self 2 (Nat.mul_pos hy hJ).ne'
  refine ⟨k,?_,pk,?_,power hJ (expense ratio (by change E ≤ X; omega) up hi) floor⟩
  · rw [res]
    unfold T
    omega
  · apply (Nat.le_div_iff_mul_le hJ).mpr
    exact (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (Y*J)).le.trans
      (Nat.pow_le_pow_right (by decide) ((show X+1 ≤ 187*T from hT).trans (by omega)))

end PrimeOrb.Spacing
#print axioms PrimeOrb.Spacing.expense
#print axioms PrimeOrb.Spacing.power
#print axioms PrimeOrb.Spacing.transfer


/-!
# Integer separation in every sufficiently large power interval

Fixed constants work on every late interval and every residue class of
the binary exponent. The separation result has no price existence or
analytic prime estimate as a premise. Its support includes the historical
host, separators, crossing calculus and finite geometry.
-/

noncomputable section
namespace PrimeOrb.Integer
open Filter FieldTarget FieldTarget.CylinderTest
open OAI.NumberTheory.Transcendence.Tensor.Diagonal
open PrimeOrb.Schedule PrimeOrb.Descent

set_option linter.concreteInstances false
set_option exponentiation.threshold 6100
set_option maxHeartbeats 1600000
set_option maxRecDepth 6500

theorem lattice :
    ∃ C D J : ℕ, 0 < D ∧ 0 < J ∧ Spacing.Frequent (fun k => Tests C D (2^k/J)) := by
  obtain ⟨a,ha,hsz⟩ := choose_parameter (Two.size+1)
  obtain ⟨K,hK,fail⟩ := Tight.windows a ha hsz
  let M := 12000*K+3
  let p := parameters a ha K M hK
  obtain ⟨C,D,hD,h⟩ := failed_patch K p.L p.H
  obtain ⟨u,hu⟩ := eventually_atTop.mp h
  refine ⟨C,D,divisor K,hD,Nat.succ_pos _,?_⟩
  unfold Spacing.Frequent
  filter_upwards [fail M, eventually_ge_atTop u] with T bad late
  obtain ⟨k,lo,hi,res,no⟩ := Tight.bounded p T bad
  have large : u ≤ 2^k := (show u ≤ k by omega).trans Nat.lt_two_pow_self.le
  exact ⟨k,lo,hi,res,hu _ large no⟩

theorem rational :
    ∃ C D J : ℕ, 0 < D ∧ 0 < J ∧ ∀ a b : ℕ, 1015*b < 187*a →
      ∀ᶠ Y : ℕ in atTop, ∀ c : ℕ, ∃ k, k % 12 = c % 12 ∧
        Tests C D (2^k/J) ∧ Y ≤ 2^k/J ∧ (2^k/J)^b ≤ Y^a := by
  obtain ⟨C,D,J,hD,hJ,h⟩ := lattice
  exact ⟨C,D,J,hD,hJ,Spacing.transfer h J hJ⟩

theorem seventh :
    ∃ C D J : ℕ, 0 < D ∧ 0 < J ∧
      ∀ᶠ Y : ℕ in atTop, ∀ c : ℕ, ∃ k q : ℕ, k % 12 = c % 12 ∧ q = 2^k/J ∧
        Y ≤ q ∧ q^7 ≤ Y^38 ∧ Tests C D q ∧ ¬ RootedPrice.Fit (C+5) D q := by
  obtain ⟨C,D,J,hD,hJ,h⟩ := rational
  refine ⟨C,D,J,hD,hJ,?_⟩
  filter_upwards [h 38 7 (by decide), eventually_gt_atTop 0] with Y hit hy c
  obtain ⟨k,hk,test,lo,hi⟩ := hit c
  exact ⟨k,_,hk,rfl,lo,hi,test,blocks (hy.trans_le lo) test⟩

theorem sixth :
    ∃ C D : ℕ, 0 < D ∧
      ∀ᶠ Y : ℕ in atTop, ∃ q, Y ≤ q ∧ q ≤ Y^6 ∧ Tests C D q := by
  obtain ⟨C,D,J,hD,_,h⟩ := rational
  refine ⟨C,D,hD,?_⟩
  filter_upwards [h 6 1 (by decide)] with Y hit
  obtain ⟨k,_,test,lo,hi⟩ := hit 0
  rw [pow_one] at hi
  exact ⟨_,lo,hi,test⟩

theorem separation : Separation := by
  obtain ⟨C,D,hD,h⟩ := sixth
  refine ⟨C,D,hD,?_⟩
  intro away
  obtain ⟨u,hu⟩ := eventually_atTop.mp away
  obtain ⟨Y,hit,late⟩ := (h.and (eventually_ge_atTop u)).exists
  obtain ⟨q,lo,_,ok⟩ := hit
  exact hu q (late.trans lo) ok

theorem obstruction : RootedPrice.Obstruction :=
  block separation

end PrimeOrb.Integer
end
#print axioms PrimeOrb.Integer.lattice
#print axioms PrimeOrb.Integer.rational
#print axioms PrimeOrb.Integer.seventh
#print axioms PrimeOrb.Integer.sixth
#print axioms PrimeOrb.Integer.separation
#print axioms PrimeOrb.Integer.obstruction


/-!
# Twelve simultaneous tests and the four-site consequence

Distinct binary exponent classes give distinct integer widths. The
last implication supplies the four-site witness for the arithmetic proof.
-/
noncomputable section
namespace PrimeOrb.Integer
open Filter FieldTarget FieldTarget.CylinderTest

theorem double {J a b : ℕ} (hj : 0 < J) (hlt : a < b) :
    2 * (2^a/J) ≤ 2^b/J := by
  apply (Nat.le_div_iff_mul_le hj).mpr
  rw [mul_assoc]
  have h := Nat.div_mul_le_self (2^a) J
  exact (Nat.mul_le_mul_left 2 h).trans
    (by rw [← pow_succ']; exact Nat.pow_le_pow_right (by decide) hlt)

theorem twelve :
    ∃ C D : ℕ, 0 < D ∧ ∀ᶠ Y : ℕ in atTop, ∃ q : Fin 12 → ℕ,
      (∀ i, Y ≤ q i ∧ (q i)^7 ≤ Y^38 ∧ Tests C D (q i) ∧
        ¬ RootedPrice.Fit (C+5) D (q i)) ∧
      (∀ i j, i ≠ j → 2 * q i ≤ q j ∨ 2 * q j ≤ q i) ∧
      Function.Injective q := by
  obtain ⟨C,D,J,hD,hJ,h⟩ := seventh
  refine ⟨C,D,hD,?_⟩
  filter_upwards [h,eventually_gt_atTop 0] with Y good hy
  choose k q matchK eq lo hi testing block using fun i : Fin 12 => good i
  have apart (i j : Fin 12) (hne : i ≠ j) : 2 * q i ≤ q j ∨ 2 * q j ≤ q i := by
    have neq : k i ≠ k j := by
      intro e
      apply hne
      apply Fin.ext
      have u := matchK i
      rw [e,matchK j,Nat.mod_eq_of_lt i.isLt,Nat.mod_eq_of_lt j.isLt] at u
      exact u.symm
    rw [eq i,eq j]
    exact (lt_or_gt_of_ne neq).imp (double hJ) (double hJ)
  refine ⟨q,fun i => ⟨lo i,hi i,testing i,block i⟩,apart,?_⟩
  intro i j eqij
  by_contra neq
  have hh := lo i
  rcases apart i j neq with h | h <;> omega

theorem failure : Four.Failure :=
  fun h => RootedPrice.cannot_buy obstruction (h.buy rfl)

theorem square : Four.Square :=
  Four.failure_iff_square.mp failure

theorem pair : type_of% (@OrbArithmetic.price_pair) :=
  Four.pair (Four.of_failure failure)

theorem statement : _root_.ExtendedRiemannHypothesis.Statement :=
  Four.of_order_failure failure

end PrimeOrb.Integer
end
#print axioms PrimeOrb.Integer.twelve
#print axioms PrimeOrb.Integer.failure
#print axioms PrimeOrb.Integer.square
#print axioms PrimeOrb.Integer.pair
#print axioms PrimeOrb.Integer.statement


/-!
# Compression along a finite sequence of widths

Adapted from OpenAI math, Tensor/Diagonal/GrammarStep, revision
0a7d702ba75db81ba09de7600adeefcd637588c1 (Apache-2.0).
There can be fewer rounds than the scale index. The reserve at
the start pays for the library and the last quota stays unchanged.
The widths need only grow by a factor of at least 4096 per round.
-/
noncomputable section
namespace PrimeOrb.Flex
open Filter OAI.NumberTheory.Transcendence.Tensor.Diagonal
open Grammar Grammar.Params
set_option exponentiation.threshold 6100
set_option linter.concreteInstances false
set_option maxHeartbeats 1900000
set_option maxRecDepth 6400

def left (p : Params) (z : ℕ) (s : Scale) (R r : ℕ) :=
  p.a^(R-r) * (terminals z s * s.B 1)

theorem left_step (p : Params) (z : ℕ) (s : Scale) {R r : ℕ} (hr : r < R) :
    left p z s R r = p.a * left p z s R (r+1) := by
  rw [left,left,show R-r = R-(r+1)+1 by omega, pow_succ',mul_assoc]

theorem left_end (p : Params) (z : ℕ) (s : Scale) (R : ℕ) :
    left p z s R R = s.N * s.B z * s.B 1 := by simp [left,terminals]

theorem widen {n K w w' Z area : ℕ} {D : Type} {U : Kit n D}
    (h : Well U K w Z area) (le : w ≤ w') : Well U K w' Z area :=
  ⟨h.size,h.heat,h.charge,fun t => (h.records t).trans
    (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ le))⟩

/-- All estimates in this record are uniform over the schedule and round count. -/
structure Bounds (p : Params) (m z e : ℕ) (s : Scale) : Prop where
  reserve : 4*p.a*p.K ≤ s.B 1
  basic : 12*p.K ≤ s.B 1
  buffer : p.buffer (width 1005 s s.T) ≤ s.B (1005+50)
  depth : p.depth (width 1005 s s.T) (p.quota z s 0) ≤ s.D
  labels : overhead p.K e (area m s s.T) (p.cap 1005 s s.T) (dim s.T) ≤ 2^(s.B 1)
  dimensions : dim s.T ≤ s.B 1
  final_cap : p.cap 1005 s s.T ≤ 2^(s.B 1)

theorem eventual_bounds (p : Params) (m z e : ℕ) :
    ∀ᶠ s in large, Bounds p m z e s := by
  filter_upwards [large_B (4*p.a*p.K),large_B (12*p.K),
    width_slack 1005 ((p.H+p.M)*2) (p.K*p.q^p.K + p.B), depth_slack p z 1005,
    label_slack p m 1005 e, dim_bound, (cap_cost p 1005).close (by decide)]
    with s hres hbasic hbuf hdep hl hdim hcap
  refine ⟨hres,hbasic,?_,hdep,hl,hdim.trans (Cost.below s (by decide)).le,hcap⟩
  rw [buffer,patchBits,← mul_assoc]
  exact hbuf.trans (s.B_mono (by decide))

structure Path (p : Params) (m z e : ℕ) (s : Scale) (R u h : ℕ) (W : ℕ → ℕ) : Prop where
  base : Bounds p m z e s
  rounds : 0 < R
  limit : R ≤ s.T
  shrink : 1 < p.a
  stock : s.B m ≤ p.a^R
  initial : s.B m * 2^u ≤ 2^(W 0)
  lower (r : ℕ) : r ≤ R → s.B 1 ≤ W r
  upper (r : ℕ) : r ≤ R → W r ≤ width 1005 s s.T
  grows (r : ℕ) : r < R → 4096*W r ≤ W (r+1)
  patch (r : ℕ) : r < R → p.CanPatch (W r)
  final_width : (p.K+1) * W R + 3 ≤ h

variable {p : Params} {m z e R u h : ℕ} {s : Scale} {W : ℕ → ℕ}
namespace Path
variable (π : Path p m z e s R u h W)
include π

theorem drop {r} (hr : r < R) : left p z s R (r+1) < left p z s R r := by
  have hpos : 0 < left p z s R (r+1) :=
    Nat.mul_pos (Nat.pow_pos p.apos)
      (Nat.mul_pos (Nat.mul_pos s.N_pos (s.B_pos _)) (s.B_pos _))
  rw [left_step p z s hr]
  simpa using Nat.mul_lt_mul_of_pos_right π.shrink hpos

theorem start_supply : terminals z s * s.B m ≤ left p z s R 0 := by
  rw [left,Nat.sub_zero,mul_left_comm]
  exact Nat.mul_le_mul_left _ (π.stock.trans (Nat.le_mul_of_pos_right _ (s.B_pos _)))

theorem terminals_bound (r) : 4*p.a*p.K * terminals z s ≤ left p z s R r := by
  rw [mul_comm]
  exact (Nat.mul_le_mul_left _ π.base.reserve).trans
    (Nat.le_mul_of_pos_left _ (Nat.pow_pos p.apos))

theorem buffer_le_cap {r} (hr : r ≤ R) :
    p.buffer (W r) ≤ p.cap 1005 s r := by
  have h : s.B (1005+50) ≤ p.cap 1005 s r := by
    simpa [cap] using p.cap_mono 1005 s (Nat.zero_le r)
  refine le_trans ?_ (π.base.buffer.trans h)
  unfold Params.buffer patchBits
  gcongr
  exact π.upper _ hr

theorem labels_ok {r d} (hr : r ≤ R) (hd : d ≤ dim r) :
    overhead p.K e (area m s r) (p.cap 1005 s r) d ≤ 2^(W r) := by
  have le := hr.trans π.limit
  exact (overhead_mono (area_mono _ _ le) (p.cap_mono _ _ le) (hd.trans (dim_mono le))).trans
    (π.base.labels.trans (Nat.pow_le_pow_right (by decide) (π.lower _ hr)))

theorem depth_ok {r} (hr : r ≤ R) : p.depth (W r) (left p z s R r) ≤ s.D := by
  refine le_trans ?_ π.base.depth
  have wl := π.upper _ hr
  have ll : left p z s R r ≤ p.quota z s 0 := by
    unfold left quota
    rw [Nat.sub_zero]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right p.apos
      ((Nat.sub_le _ _).trans π.limit))
  unfold Params.depth patchBits
  gcongr

end Path

variable {X : Type} {b : X → ℕ}

structure Level (p : Params) (m z : ℕ) (s : Scale) (R : ℕ) (W : ℕ → ℕ)
    (S : ∀ x : X, Slab (b x)) (r : ℕ) where
  D : Type
  [finite : Finite D]
  dim_le : Nat.card D ≤ dim r
  G : CostGate D
  ok : GateOK G s.D
  U : ∀ x, Kit (b x) D
  well (x : X) : Well (U x) p.K (W r) (p.cap 1005 s r) (area m s r)
  invariant {I : Type} [Fintype I] (a : I → X)
      (ha : ∑ i, b (a i) ≤ terminals z s)
      (x : ∀ i, Fin (b (a i)) → Bool) (j : ℤ) (hj : j ≤ 0) :
    Near (err (left p z s R r)) ((2:ℝ)^j * ((∏ i, (S (a i)).value (x i) : ℤ) : ℝ))
      (bundleValue (fun i => U (a i)) G x j) ∧
    Budgeted (fun i => U (a i)) G x j p.q (left p z s R r)
      (if r = 0 then fun _ => True else fun v => -(s.D:ℤ) ≤ v)

attribute [instance] Level.finite

namespace Path

variable {S : ∀ x : X, Slab (b x)} (π : Path p m z e s R u h W)
include π

theorem start (hb : ∀ x, 0 < b x) (hs : ∀ x, (S x).Small (s.B m) u) :
    Nonempty (Level p m z s R W S 0) := by
  refine ⟨{
    D := Unit
    dim_le := by simp [dim]
    G := Init.gate
    ok := ⟨fun _ => by simp [Init.gate], fun _ => by simp [Init.gate], rfl, rfl⟩
    U := fun x => Init.kit (S x) (hb x) (hs x)
    well := fun x => ?_
    invariant := ?_
  }⟩
  · simpa [area] using
      Init.well (K := p.K) (Z := p.cap 1005 s 0) (S x) (hb x) (hs x) π.initial
  · intro I _ a ha x j hj
    constructor
    · rw [Init.bundle _ _ _ hj]
      exact (Near.refl _).mono (err_nonneg _)
    · exact Init.budgeted _ _ _
        ((Nat.mul_le_mul_right _ ha).trans π.start_supply) (by simp)

theorem advance [HasPanelCert] [HasOpenLift] [SparseGenus]
    {r : ℕ} (hr : r < R) (u : Level p m z s R W S r)
    (hb : ∀ x, b x ≤ area m s r)
    (sep : SepScheme (area m s r) p.rate p.K)
    (hsep : Nat.card sep.alphabet ≤ (area m s r + 2)^e) :
    Nonempty (Level p m z s R W S (r+1)) := by
  have hw := π.base.basic.trans (π.lower r hr.le)
  have h4 : 4 ≤ W r := by have := p.kpos; omega
  have hpos : 0 < W r := by omega
  choose L ref ready using fun x =>
    reset (u.well x) h4 (hb x) sep hsep (π.labels_ok hr.le u.dim_le)
  choose A h using fun x =>
    p.catalog (ready x) (π.patch r hr) u.G
  let refines x := Classical.choice (ref x)
  let := Fintype.ofFinite u.D
  refine ⟨{
    D := Extended u.D
    dim_le := ?_
    G := p.gate (W r) (left p z s R r) u.G
    ok := p.gate_ok u.ok hpos (π.depth_ok hr.le)
    U := fun x => (A x).output.full
    well := ?_
    invariant := ?_
  }⟩
  · rw [extended_card]
    exact (Nat.add_le_add_right u.dim_le 4).trans (by unfold dim; omega)
  · intro x
    refine widen ?_ (π.grows _ hr)
    unfold cap area
    rw [pow_succ', pow_succ', mul_assoc, mul_assoc]
    exact (h x).well hw (π.buffer_le_cap hr.le)
  · intro I _ a ha x j hj
    obtain ⟨hn,hb⟩ := u.invariant a ha x j hj
    have hb' := hb.of_proj (fun i => (refines (a i)).toProj)
    have ht : 4*p.a*p.K * ∑ i, b (a i) ≤ left p z s R r :=
      (Nat.mul_le_mul_left _ ha).trans (π.terminals_bound r)
    have ht' : ∑ i, b (a i) ≤ left p z s R r :=
      (Nat.le_mul_of_pos_left _ (Nat.mul_pos (Nat.mul_pos (by decide) p.apos) p.kpos)).trans ht
    constructor
    · rw [← Kit.Refines.value (fun i => refines (a i))] at hn
      have drop := π.drop hr
      exact hn.trans_budget (Step.near (fun i => h (a i)) hpos ht' u.ok hb') drop (by omega)
    · rw [ite_eq_right (by omega)]
      exact Step.budgeted (fun i => h (a i)) hpos ht (left_step p z s hr).le
        (π.depth_ok hr.le)

theorem finish (v : ℕ) (slack : h ≤ s.B (v+100)) (u : Level p m z s R W S R) :
    ∃ c : Compression s z v S, ∀ x, Nat.card (c.kit x).R ≤ 2^h := by
  have hc := (p.cap_mono 1005 s π.limit).trans π.base.final_cap
  refine ⟨{
    D := u.D
    dim := u.dim_le.trans ((dim_mono π.limit).trans π.base.dimensions)
    costGate := u.G
    slope := u.ok.slope
    limit := u.ok.limit
    kit := fun x => (u.U x).trim
    tiny := fun x => (u.well x).tiny_trim (π.final_width.trans slack) hc
    near := ?_
    bounds := ?_
  },fun x => ((u.well x).tiny_trim π.final_width hc).records⟩
  · intro I _ a ha x j hj
    rw [Kit.Refines.value (fun i => (u.U (a i)).trimRefines), ← left_end p z s R]
    exact (u.invariant a ha x j hj).1
  · intro I _ a ha x j hj c
    change u.G.Accept j (bill c) → _
    intro h
    have hb := (u.invariant a ha x j hj).2
    rw [ite_eq_right π.rounds.ne', left_end] at hb
    obtain ⟨hv,hd⟩ := hb.of_proj (fun i => (u.U (a i)).trimRefines.toProj) c h
    exact ⟨(size_le_volume p.qpos c).trans hv, hd, u.ok.nonpos h⟩

theorem compress (v : ℕ) (slack : h ≤ s.B (v+100)) [HasPanelCert] [HasOpenLift] [SparseGenus]
    (sep : ∀ r < R, ∃ c : SepScheme (area m s r) p.rate p.K,
      Nat.card c.alphabet ≤ (area m s r + 2)^e)
    (hb : ∀ x, 0 < b x) (hs : ∀ x, (S x).Small (s.B m) u) :
    ∃ c : Compression s z v S, ∀ x, Nat.card (c.kit x).R ≤ 2^h := by
  suffices h : ∀ r ≤ R, Nonempty (Level p m z s R W S r) from
    π.finish v slack (Classical.choice (h R le_rfl))
  intro r hr
  induction r with
  | zero => exact π.start hb hs
  | succ r ih =>
    obtain ⟨u⟩ := ih (by omega)
    obtain ⟨sp,hsp⟩ := sep r hr
    refine π.advance hr u ?_ sp hsp
    intro x
    calc
      b x ≤ Nat.card (S x).V := by
        simpa using Nat.card_le_card_of_injective _ (S x).panel.root_injective
      _ ≤ s.B m := (hs x).size
      _ ≤ _ := by simpa [area] using area_mono m s (Nat.zero_le r)

end Path
end PrimeOrb.Flex
end
#print axioms PrimeOrb.Flex.widen
#print axioms PrimeOrb.Flex.eventual_bounds
#print axioms PrimeOrb.Flex.Path.advance
#print axioms PrimeOrb.Flex.Path.finish
#print axioms PrimeOrb.Flex.Path.compress


/-!
# First and second stages with their own input and output sizes

The construction of the second slab and compressed phase adapts
Tensor/Diagonal/PhaseBSlabs and PhaseBOutput, OpenAI math revision
0a7d702ba75db81ba09de7600adeefcd637588c1 (Apache-2.0).
The second stage starts at its actual slab width plus the ten-bit
encoding overhead. The output bounds used by the host do not change.
-/

noncomputable section
namespace PrimeOrb.Slots
open Filter OAI.NumberTheory.Transcendence.Tensor.Diagonal
open Grammar Grammar.Params PrimeOrb.Schedule
open private Recut.Starter.codec_fast Recut.Starter.lab_easy
  Recut.Starter.wt_easy Recut.Starter.wt_bound Recut.Starter.compiled_sum
  from OAI.NumberTheory.Transcendence.Tensor.Diagonal.PhaseBSlabs

set_option exponentiation.threshold 6100
set_option linter.concreteInstances false
set_option maxHeartbeats 2100000
set_option maxRecDepth 6500
variable {s : Scale}

theorem slabs (u : Recut.Starter s) :
    ∃ S : (n : Recut.Index s) → Slab (Recut.terminals n),
      (∀ n, (S n).Small (s.B Two.size) (s.B 1000 + 10)) ∧
      (∀ j : u.Job, (S j.index).value (u.bits j) = u.factor j) := by
  choose S small value using fun n => (Recut.Starter.codec_fast u n).slab
    ((Recut.Starter.lab_easy u n).mono (Nat.zero_le _)) (Recut.Starter.wt_easy u n) (Recut.Starter.wt_bound u n)
  refine ⟨S, fun n => (small n).mono ?_ le_rfl,
    fun j => (value _ _).trans (Recut.Starter.compiled_sum u j)⟩
  unfold Two.size
  diag_bound s [n.isLt]

def Second (s : Scale) : Prop :=
  ∀ S : (n : Recut.Index s) → Slab (Recut.terminals n),
    (∀ n, (S n).Small (s.B Two.size) (s.B 1000 + 10)) →
    Nonempty (Compression s Recut.recutIndex 10000 S)

theorem second (h : Second s) (A : Soup s) (small : A.SmallA) (fast : A.FastA) :
    ∃ B : Soup s, B.SmallB ∧ B.FastB ∧ ∀ x, Near (1/4) (A.val x) (B.val x) := by
  obtain ⟨f⟩ := fast
  let u : Recut.Starter s := ⟨A, small, f⟩
  obtain ⟨S,hs,spec⟩ := slabs u
  obtain ⟨c⟩ := h S hs
  let E : Recut.Stage u := ⟨S,spec,c⟩
  refine ⟨E.output, E.small, E.fast, fun x => ?_⟩
  rw [E.value_eq]
  exact E.value_near x

theorem pointwise (s : Scale) (a : Wide.First s) (b : Second s) : False := by
  let : SparseGenus := SparseGenus.assemblyStep
  let : HasMeso := @HasMeso.assemblyStep Graded.Numeric.assemblyStep
  obtain ⟨F,hfast,switch⟩ := Host.assemblyStep s
  obtain ⟨A,small,fast,before⟩ := Wide.first a F hfast
  obtain ⟨B,hsize,hrun,after⟩ := second b A small fast
  obtain ⟨x,jump⟩ := switch B hsize hrun
  have h := ((before x).trans (after x)).diag jump
  norm_num at h

/-- The right endpoint is included. The stride leaves exactly twelve
bits to cover the next call to the grammar. -/
def gap (n : ℕ) := n+13

def Available (p : Params) (n start R : ℕ) : Prop :=
  ∀ r < R, ∃ W, 2^(start + gap n*r) ≤ W ∧ W ≤ 2^(start + gap n*r+n+1) ∧ p.CanPatch W

theorem select {p : Params} {n start R : ℕ} (success : Available p n start R) :
    ∃ W : ℕ → ℕ, (∀ r, 2^(start + gap n*r) ≤ W r ∧ W r ≤ 2^(start + gap n*r+n+1)) ∧
      (∀ r < R, p.CanPatch (W r)) := by
  have hall : ∀ r, ∃ w, (2^(start + gap n*r) ≤ w ∧ w ≤ 2^(start + gap n*r+n+1)) ∧
      (r < R → p.CanPatch w) := by
    intro r
    by_cases hr : r < R
    · obtain ⟨w,l,h,c⟩ := success r hr
      exact ⟨w,⟨l,h⟩,fun _ => c⟩
    · exact ⟨_,⟨le_rfl,Nat.pow_le_pow_right (by decide) (by omega)⟩,fun h => (hr h).elim⟩
  choose W h c using hall
  exact ⟨W,h,c⟩

theorem rise {W : ℕ → ℕ} {n start : ℕ}
    (h : ∀ r, 2^(start + gap n*r) ≤ W r ∧ W r ≤ 2^(start + gap n*r+n+1)) (r : ℕ) :
    4096 * W r ≤ W (r+1) := by
  calc
    _ ≤ 2^12 * 2^(start + gap n*r+n+1) := Nat.mul_le_mul_left _ (h r).2
    _ = 2^(start + gap n*(r+1)) := by
      rw [← pow_add, Nat.mul_succ]
      congr 1
      unfold gap
      omega
    _ ≤ _ := (h (r+1)).1

theorem finish {K w v R h : ℕ} (late : 4*(K+4) ≤ 2^R) (small : w ≤ 2^v)
    (budget : 2^(R+v)/4 ≤ h) : (K+1)*w+3 ≤ h := by
  apply le_trans _ budget
  rw [Nat.le_div_iff_mul_le (by decide : 0 < 4), pow_add]
  have a := Nat.mul_le_mul_right (2^v) late
  have b := Nat.mul_le_mul_left (K+1) small
  have c : 1 ≤ (2:ℕ)^v := Nat.pow_pos (by decide)
  nlinarith only [a,b,c]

theorem route {p : Params} {m z e R n start u h : ℕ} {s : Scale}
    (bd : Flex.Bounds p m z e s) (rounds : 0 < R) (stop : R ≤ s.T)
    (late : 4*(p.K+4) ≤ 2^R) (shrink : 1 < p.a) (stock : s.B m ≤ p.a^R)
    (initial : m*s.T+u ≤ 2^start) (lower : s.T ≤ start)
    (upper : start + gap n*R + n + 1 ≤ 1006*s.T)
    (budget : 2^(R + (start + gap n*R+n+1))/4 ≤ h) (calls : Available p n start R) :
    ∃ W, Flex.Path p m z e s R u h W := by
  obtain ⟨W,hW,go⟩ := select calls
  refine ⟨W,bd,rounds,stop,shrink,stock,?_,?_,?_,fun r _ => rise hW r,go,
    finish late (hW R).2 budget⟩
  · rw [s.B_eq,← pow_add]
    apply Nat.pow_le_pow_right (by decide)
    exact initial.trans (by simpa using (hW 0).1 : 2^start ≤ W 0)
  · intro r _
    rw [s.B_one]
    exact (Nat.pow_le_pow_right (by decide) (by omega)).trans (hW r).1
  · intro r hr
    have := Nat.mul_le_mul_left (gap n) hr
    apply le_trans (hW r).2
    apply le_trans _ (start_width 1005 s s.T)
    rw [s.B_eq]
    exact Nat.pow_le_pow_right (by decide) (by omega)

end PrimeOrb.Slots
end
#print axioms PrimeOrb.Slots.pointwise
#print axioms PrimeOrb.Slots.rise
#print axioms PrimeOrb.Slots.route


/-!
# A missing interval in one of the two compression schedules

All choices of patch width within each slot are admitted. If each slot
in both schedules offers a patch, the flexible iteration gives both
approximations to the same host. The switch then gives a contradiction.
-/
noncomputable section
namespace PrimeOrb.Slots
open Filter OAI.NumberTheory.Transcendence.Tensor.Diagonal
open Grammar Grammar.Params PrimeOrb.Schedule

set_option linter.concreteInstances false
set_option exponentiation.threshold 6200
set_option maxHeartbeats 2200000
set_option maxRecDepth 6800

def low (n T R : ℕ) := 1000*T - 2*gap n*R
def high (n T R : ℕ) := 1000*T + gap n*R

structure ReadyAt (p : Params) (e : ℕ) (s : Scale) : Prop where
  first : Flex.Bounds p Two.size Two.volumeA e s
  second : Flex.Bounds p Two.size Recut.recutIndex e s
  left : s.B Two.size * 2^(s.B 100) ≤ 2^(s.B 101)
  right : (Two.size+10)*s.T ≤ s.B 1

theorem ready (p : Params) (e : ℕ) : ∀ᶠ s in large, ReadyAt p e s := by
  filter_upwards [Flex.eventual_bounds p Two.size Two.volumeA e,
    Flex.eventual_bounds p Two.size Recut.recutIndex e,
    initial_slack Two.size 100, initial_slack (Two.size+10) 0]
    with s a b l r
  refine ⟨a,b,l,?_⟩
  rw [s.B_eq (Two.size+10),← pow_add] at r
  exact (Nat.le_add_right _ _).trans ((Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp r)

variable {p : Params} {s : Scale} {e n R : ℕ}

theorem lock (hr : 0 < R) (hg : gap n*R ≤ s.T) :
    R ≤ s.T ∧ 101*s.T ≤ low n s.T R ∧
    R + (low n s.T R + gap n*R + n + 1) ≤ 1000*s.T ∧
    s.T ≤ high n s.T R ∧
    R + (high n s.T R + gap n*R + n + 1) ≤ 1006*s.T := by
  have h₂ := Nat.mul_le_mul_right R (show 13 ≤ gap n by unfold gap; omega)
  have h₃ : R+n+1 ≤ gap n*R := by
    have := Nat.le_mul_of_pos_right n hr
    unfold gap
    rw [Nat.add_mul]
    omega
  unfold low high
  rw [Nat.mul_assoc 2]
  omega

theorem contradiction (sep : Separators p e) (bd : ReadyAt p e s)
    (hr : 0 < R) (hg : gap n*R ≤ s.T) (late : 4*(p.K+4) ≤ 2^R)
    (shrink : 1 < p.a) (stock : s.B Two.size ≤ p.a^R)
    (a : Available p n (low n s.T R) R) (b : Available p n (high n s.T R) R) : False := by
  let : HasPanelCert := @HasPanelCert.assemblyStep HasNames.assemblyStep
  let : HasOpenLift := HasOpenLift.assemblyStep
  let : SparseGenus := SparseGenus.assemblyStep
  obtain ⟨limit,la,ua,lb,ub⟩ := lock hr hg
  have ini : Two.size*s.T+s.B 100 ≤ 2^(low n s.T R) := by
    have x := bd.left
    rw [s.B_eq Two.size, ← pow_add, s.B_eq 101] at x
    exact ((Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp x).trans
      (Nat.pow_le_pow_right (by decide) la)
  have inb : Two.size*s.T+(s.B 1000+10) ≤ 2^(high n s.T R) := by
    have t := s.T_pos
    have y := bd.right.trans (s.B_mono (by decide : 1 ≤ 1000))
    rw [Nat.add_mul] at y
    have one : 1 ≤ gap n*R := Nat.mul_pos (by unfold gap; omega) hr
    apply le_trans _ (Nat.pow_le_pow_right (by decide)
      (show 1000*s.T+1 ≤ high n s.T R by unfold high; omega))
    rw [pow_succ,← s.B_eq]
    omega
  have budgetA : 2^(R + (low n s.T R + gap n*R+n+1))/4 ≤ s.B 1000/4 := by
    rw [s.B_eq]
    exact Nat.div_le_div_right (Nat.pow_le_pow_right (by decide) ua)
  have budgetB : 2^(R + (high n s.T R + gap n*R+n+1))/4 ≤ s.B (10000+100) := by
    apply le_trans (Nat.div_le_self _ _)
    rw [s.B_eq]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  obtain ⟨A,pa⟩ := route bd.first hr limit late shrink stock ini (by omega)
    (by omega) budgetA a
  obtain ⟨B,pb⟩ := route bd.second hr limit late shrink stock inb lb (by omega) budgetB b
  have pos : 0 < s.arity := (Nat.mul_pos s.L_pos s.n_pos).trans_le (Nat.le_add_left ..)
  apply pointwise s
  · intro q small
    obtain ⟨c,hc⟩ := pa.compress (S := fun _ : Unit => q) 900 (Nat.div_le_self _ _)
      (fun r _ => sep (area Two.size s r)) (fun _ => pos) (fun _ => small)
    exact ⟨c,hc ()⟩
  · intro S small
    obtain ⟨c,_⟩ := pb.compress (S := S) 10000 le_rfl
      (fun r _ => sep (area Two.size s r)) Recut.terminals_pos small
    exact ⟨c⟩

def lower (d n : ℕ) := 1000*d - 2*gap n
def upper (d n : ℕ) := 1000*d + 3*gap n

/-- The full interval of missing grammar calls, before integer division. -/
def Missing (p : Params) (n k : ℕ) : Prop :=
  ∀ w, 2^k ≤ w → w ≤ 2^(k+n+1) → ¬ p.CanPatch w

theorem extract {d : ℕ} (hr : 0 < R)
    (bad : ¬ (Available p n (low n (d*R) R) R ∧ Available p n (high n (d*R) R) R)) :
    ∃ k, lower d n * R ≤ k ∧ k+n+2 ≤ upper d n * R ∧ Missing p n k := by
  have g : n+2 ≤ gap n*R :=
    (show n+2 ≤ gap n by unfold gap; omega).trans (Nat.le_mul_of_pos_right _ hr)
  have lowEq : lower d n*R = low n (d*R) R := by
    rw [lower,Nat.sub_mul, low, Nat.mul_assoc 1000]
  have upEq : upper d n*R = 1000*(d*R)+3*(gap n*R) := by
    rw [upper,Nat.add_mul,Nat.mul_assoc,Nat.mul_assoc]
  rw [lowEq,upEq]
  by_contra! deny
  apply bad
  have slot (t : ℕ) (ht : t = low n (d*R) R ∨ t = high n (d*R) R) :
      Available p n t R := by
    intro r h
    have := Nat.mul_le_mul_left (gap n) h.le
    have low₀ : low n (d*R) R ≤ t+gap n*r := by
      rcases ht with rfl|rfl
      · omega
      · unfold low high; omega
    have up₀ : t+gap n*r+n+2 ≤ 1000*(d*R)+3*(gap n*R) := by
      rcases ht with rfl|rfl
      · unfold low; omega
      · unfold high; omega
    have x := deny _ low₀ up₀
    unfold Missing at x
    push Not at x
    exact x
  exact ⟨slot _ (.inl rfl),slot _ (.inr rfl)⟩

theorem windows (d : ℕ) (hd : 0 < d) (a : ℕ) (ha : 0 < a)
    (formula : a = 2^((Two.size+1)*d)) :
    ∃ K, ∃ hk : 0 < K, ∀ M,
      ∀ᶠ R : ℕ in atTop, ∀ n, gap n ≤ d →
        ∃ k, lower d n * R ≤ k ∧ k+n+2 ≤ upper d n * R ∧
          Missing (parameters a ha K M hk) n k := by
  obtain ⟨K,e,hK,sep⟩ := @HasSeparator.scheme HasSeparator.assemblyStep (12*a)
  refine ⟨K,hK,fun M => ?_⟩
  let p := parameters a ha K M hK
  obtain ⟨U,hu⟩ := eventually_atTop.mp (every_scale.and (eventually_comap.mp (ready p e)))
  filter_upwards [eventually_ge_atTop U,eventually_ge_atTop (4*(K+4))]
    with R hR hlate n hn
  have hT : U ≤ d*R := hR.trans (Nat.le_mul_of_pos_left _ hd)
  obtain ⟨⟨s,hs⟩,ok⟩ := hu _ hT
  have go := ok s hs
  have hr : 0 < R := by omega
  have hg := Nat.mul_le_mul_right R hn
  rw [← hs] at hg
  have late : 4*(p.K+4) ≤ 2^R := hlate.trans Nat.lt_two_pow_self.le
  have shrink : 1 < p.a := by
    change 1 < a
    rw [formula]
    exact Nat.one_lt_two_pow (Nat.mul_pos (Nat.succ_pos _) hd).ne'
  have stock : s.B Two.size ≤ p.a^R := by
    change s.B Two.size ≤ a^R
    rw [s.B_eq,hs,formula,← pow_mul,mul_assoc]
    exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ (Nat.le_succ _))
  apply extract hr
  rw [← hs]
  exact fun x => contradiction (p := p) (e := e) sep go hr hg late shrink stock x.1 x.2

end PrimeOrb.Slots
end
#print axioms PrimeOrb.Slots.ready
#print axioms PrimeOrb.Slots.lock
#print axioms PrimeOrb.Slots.contradiction
#print axioms PrimeOrb.Slots.extract
#print axioms PrimeOrb.Slots.windows


/-!
# Multiplication of signed four-site tests

External letters and each pair of hidden ports are joined separately.
The four faces retain their cyclic order. In particular each factor can
use its own split of the two hidden widths. All four signs are retained.
-/

noncomputable section
namespace PrimeOrb.Product
open FieldTarget FieldTarget.CylinderTest FieldTarget.AxisTables
open OAI.NumberTheory.Transcendence.Tensor.Diagonal.Crossing
open Finset

set_option maxHeartbeats 1100000
set_option maxRecDepth 4500

variable {w v u s p q : ℕ}

def join (w v : ℕ) : Label w × Label v ≃ Label (w+v) :=
  finProdFinEquiv.trans (finCongr (pow_add 2 w v).symm)

theorem join_iff (x y : Label w) (a b : Label v) :
    join w v (x,a) = join w v (y,b) ↔ x = y ∧ a = b := by
  rw [Equiv.apply_eq_iff_eq, Prod.mk.injEq]

def pair (w v : ℕ) : Pair w × Pair v ≃ Pair (w+v) where
  toFun r := (join w v (r.1.1,r.2.1),join w v (r.1.2,r.2.2))
  invFun x := (((join w v).symm x.1 |>.1,(join w v).symm x.2 |>.1),
    ((join w v).symm x.1 |>.2,(join w v).symm x.2 |>.2))
  left_inv := by intro r; simp
  right_inv := by intro x; simp

def row (w v : ℕ) : Quad w × Quad v ≃ Quad (w+v) where
  toFun r := (pair w v (r.1.1,r.2.1),pair w v (r.1.2,r.2.2))
  invFun x := (((pair w v).symm x.1 |>.1,(pair w v).symm x.2 |>.1),
    ((pair w v).symm x.1 |>.2,(pair w v).symm x.2 |>.2))
  left_inv := by intro r; simp
  right_inv := by intro x; simp

theorem target_row (x : Quad w) (y : Quad v) :
    target (row w v (x,y)) = target x * target y := by
  simp only [target,row,pair,Equiv.coe_fn_mk,join_iff]
  by_cases h : x.1.1 = x.2.1 <;> by_cases i : x.1.2 = x.2.2 <;> simp [h,i]

def table (a : Table w u p) (b : Table v s q) : Table (w+v) (u+s) (p+q) :=
  fun x i j =>
    a ((join w v).symm x).1 ((join u s).symm i).1 ((join p q).symm j).1 *
    b ((join w v).symm x).2 ((join u s).symm i).2 ((join p q).symm j).2

theorem signs {a : Table w u p} {b : Table v s q}
    (ha : ∀ x i j, |a x i j| ≤ 1) (hb : ∀ x i j, |b x i j| ≤ 1) :
    ∀ x i j, |table a b x i j| ≤ 1 := by
  intro x i j
  rw [table,abs_mul]
  exact (mul_le_mul (ha ..) (hb ..) (abs_nonneg _) zero_le_one).trans (by norm_num)

def product (a : Term w) (b : Term v) : Term (w+v) :=
  ⟨a.u+b.u,a.v+b.v,by have := a.width; have := b.width; omega,
    table a.t₁ b.t₁, table a.t₂ b.t₂, table a.t₃ b.t₃, table a.t₄ b.t₄, a.e+b.e⟩

theorem binary_product {a : Term w} {b : Term v} (ha : Binary a) (hb : Binary b) :
    Binary (product a b) :=
  ⟨signs ha.1 hb.1,signs ha.2.1 hb.2.1,signs ha.2.2.1 hb.2.2.1,signs ha.2.2.2 hb.2.2.2⟩

theorem distribute (f : Label (u+s) → ℤ) (g : Label u → ℤ) (h : Label s → ℤ)
    (e : ∀ i j, f (join u s (i,j)) = g i * h j) :
    ∑ k, f k = (∑ i, g i) * (∑ j, h j) := by
  rw [← (join u s).sum_comp, Fintype.sum_prod_type, sum_mul_sum]
  simp only [e]

theorem read_product (a : Term w) (b : Term v) (x : Quad w) (y : Quad v) :
    read (product a b) (row w v (x,y)) = read a x * read b y := by
  simp only [FieldTarget.CylinderTest.read,Term.contract,product,row,pair,Equiv.coe_fn_mk]
  refine distribute _ _ _ fun i I => ?_
  refine distribute _ _ _ fun j J => ?_
  refine distribute _ _ _ fun k K => ?_
  refine distribute _ _ _ fun m M => ?_
  simp only [table,Equiv.symm_apply_apply]
  ring

/-- The tail column fixes one diagonal row and uses no hidden bits. -/
def point (a : Pair w) : Term w :=
  ⟨0,0,Nat.zero_le _,fun x _ _ => if x=a.1 then 1 else 0,
    fun x _ _ => if x=a.2 then 1 else 0,fun x _ _ => if x=a.1 then 1 else 0,
    fun x _ _ => if x=a.2 then 1 else 0,0⟩

theorem point_signs (a : Pair w) : Binary (point a) := by
  simp only [Binary,point]
  refine ⟨?_,?_,?_,?_⟩ <;> intro x i j <;> split <;> norm_num

theorem point_value (x : Quad w) (a : Pair w) :
    read (point a) x = if x.1 = a ∧ x.2 = a then 1 else 0 := by
  simp [FieldTarget.CylinderTest.read,point,Term.contract,Prod.ext_iff,mul_ite,ite_and]
  split_ifs <;> rfl

theorem point_sum (x : Quad w) : ∑ a, read (point a) x = target x := by
  rw [sum_eq_single x.1]
  · rw [point_value]
    simp [target,Prod.ext_iff,eq_comm]
  · intro a _ ne
    rw [point_value, ite_eq_right (fun h => ne h.1.symm)]
  · simp

end PrimeOrb.Product
end
#print axioms PrimeOrb.Product.target_row
#print axioms PrimeOrb.Product.binary_product
#print axioms PrimeOrb.Product.read_product
#print axioms PrimeOrb.Product.point_signs
#print axioms PrimeOrb.Product.point_sum


/-!
# Transfer across widths with an explicit height budget

A list covers the target up to exponent H if every bounded integer
functional annihilating the list also annihilates the target. The input
exponent carries a reserve of six bits per bit of external width for
taking partial sums in products.
-/
noncomputable section
namespace PrimeOrb.Product
open FieldTarget FieldTarget.CylinderTest FieldTarget.AxisTables
open OAI.NumberTheory.Transcendence.Tensor.Diagonal.Crossing
open Finset
set_option maxHeartbeats 1500000
set_option maxRecDepth 5500
variable {w v h k l H : ℕ}

def cost (w h : ℕ) := h + 6*w

def Covers {I : Type} (t : I → Term w) (H : ℕ) : Prop :=
  ∀ h, cost w h ≤ H → ∀ f : Quad w → ℤ,
    (∀ x, |f x| ≤ 2^h) → (∀ i, ∑ x, f x * read (t i) x = 0) →
    ∑ x, f x * target x = 0

def Offer (w k H : ℕ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (t : I → Term w), Fintype.card I ≤ 2^k ∧
    (∀ i, Binary (t i)) ∧ Covers t H

theorem contraction {f g : Quad v → ℤ}
    (hf : ∀ x, |f x| ≤ 2^h) (hg : ∀ x, |g x| ≤ 2^(2*v)) :
    |∑ x, f x * g x| ≤ 2^(h+6*v) := by
  refine (abs_sum_le_sum_abs ..).trans ?_
  calc
    _ ≤ ∑ _x : Quad v, (2:ℤ)^h * 2^(2*v) := by
      apply sum_le_sum
      intro x _
      rw [abs_mul]
      exact mul_le_mul (hf x) (hg x) (abs_nonneg _) (by positivity)
    _ = _ := by
      rw [sum_const,card_univ,card_quad,nsmul_eq_mul]
      push_cast
      rw [← pow_add,← pow_add]
      congr 1
      omega

theorem target_bound (x : Quad v) : |target x| ≤ 2^(2*v) := by
  have h : (1:ℤ) ≤ 2^(2*v) := one_le_pow₀ (by norm_num)
  unfold target
  split <;> simp only [abs_one,abs_zero] <;> omega

theorem cross {I J : Type} {t : I → Term w} {u : J → Term v}
    (signed : ∀ i, Binary (t i)) (a : Covers t H) (b : Covers u H) :
    Covers (fun p : I × J => product (t p.1) (u p.2)) H := by
  intro h hh f hf hz
  let g (x : Quad w) (y : Quad v) := f (row w v (x,y))
  let outer (x : Quad w) := ∑ y, g x y * target y
  have out : ∑ x, outer x * target x = 0 := by
    apply a (h+6*v) (by unfold cost at *; omega) outer
    · intro x
      exact contraction (fun y => hf (row w v (x,y))) target_bound
    intro i
    let inner (y : Quad v) := ∑ x, g x y * read (t i) x
    have inn : ∑ y, inner y * target y = 0 := by
      apply b (h+6*w) (by unfold cost at *; omega) inner
      · intro y
        exact contraction (fun x => hf (row w v (x,y))) (read_bound _ (signed i))
      intro j
      have z := hz (i,j)
      rw [← (row w v).sum_comp, Fintype.sum_prod_type] at z
      simp only [read_product] at z
      simp only [inner,g,sum_mul,mul_assoc]
      rw [sum_comm]
      exact z
    simp only [inner,sum_mul] at inn
    simp only [outer,sum_mul]
    rw [← inn, sum_comm]
    apply sum_congr rfl
    intro y _
    apply sum_congr rfl
    intro x _
    ring
  rw [← (row w v).sum_comp, Fintype.sum_prod_type]
  simp only [target_row]
  rw [← out]
  simp only [outer,g,sum_mul]
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro y _
  ring

theorem offer_add (a : Offer w k H) (b : Offer v l H) :
    Offer (w+v) (k+l) H := by
  obtain ⟨I,_,t,ht,st,ct⟩ := a
  obtain ⟨J,_,u,hu,su,cu⟩ := b
  refine ⟨I × J, inferInstance,fun p => product (t p.1) (u p.2),?_,
    fun p => binary_product (st p.1) (su p.2),cross st ct cu⟩
  rw [Fintype.card_prod,pow_add]
  exact Nat.mul_le_mul ht hu

theorem tail (w H : ℕ) : Offer w (2*w) H := by
  refine ⟨Pair w,inferInstance,point, (card_pair w).le,point_signs,?_⟩
  intro h _ f _ hz
  calc
    _ = ∑ x, ∑ a, f x * read (point a) x := by simp_rw [← mul_sum,point_sum]
    _ = 0 := by rw [sum_comm]; simp only [hz,sum_const_zero]

theorem product_count (x : Offer w k H) (n : ℕ) : Offer (n*w) (n*k) H := by
  induction n with
  | zero => simpa using tail 0 H
  | succ n ih =>
    rw [Nat.succ_mul, Nat.succ_mul]
    exact offer_add ih x

theorem from_bad {C D : ℕ} (bad : ¬ Tests C D w) (room : H ≤ cost w (C*w)) :
    Offer w (w/D) H := by
  unfold Tests at bad
  push Not at bad
  obtain ⟨r,t,hr,ht,no⟩ := bad
  refine ⟨Fin r,inferInstance,t,by simpa using hr,ht,?_⟩
  intro h small f hf hz
  by_contra ne
  have hh : h ≤ C*w := by unfold cost at *; omega
  exact no ⟨f,fun x => (hf x).trans (pow_le_pow_right₀ (by norm_num) hh),hz,ne⟩

theorem impossible {C D : ℕ} (good : Tests C D w)
    (count : k ≤ w/D) (reserve : cost w (C*w) ≤ H) (offers : Offer w k H) : False := by
  obtain ⟨I,_,t,ht,signed,cover⟩ := offers
  let e := (Fintype.equivFin I).symm
  obtain ⟨f,hf,hz,ne⟩ := good _ (fun i => t (e i))
    (ht.trans (Nat.pow_le_pow_right (by decide) count)) (fun i => signed _)
  apply ne
  apply cover _ reserve f hf
  intro i
  simpa only [e,Equiv.symm_apply_apply] using hz (Fintype.equivFin I i)

end PrimeOrb.Product
end
#print axioms PrimeOrb.Product.cross
#print axioms PrimeOrb.Product.offer_add
#print axioms PrimeOrb.Product.tail
#print axioms PrimeOrb.Product.product_count
#print axioms PrimeOrb.Product.from_bad
#print axioms PrimeOrb.Product.impossible


/-!
# Integer separators at every positive width

The rate in the column count can be any 1/E strictly below the
original 1/D. The price is a larger height exponent. Individual
members of the list use arbitrary legal hidden widths.
-/
noncomputable section
namespace PrimeOrb.Every
open Filter FieldTarget FieldTarget.CylinderTest PrimeOrb.Product

set_option maxHeartbeats 1800000
set_option maxRecDepth 6200
variable {C D E w q B a b : ℕ}

/-- The unused fraction of the count pays for all diagonal tail rows. -/
theorem room (hd : 0 < D) (he : D < E) (hw : 0 < w)
    (lo : 2*D*E*w ≤ q) :
    q/w * (w/E) + 2*(q%w) ≤ q/D := by
  have pe := hd.trans he
  have large : 2*D*E ≤ q/w := (Nat.le_div_iff_mul_le hw).mpr lo
  have gap : 2*D*E + q/w*D ≤ q/w*E := by
    have v := Nat.mul_le_mul_left (q/w) (show D+1 ≤ E from he)
    rw [Nat.mul_succ] at v
    omega
  have x := Nat.mul_le_mul_right w gap
  have y := Nat.mul_le_mul_left (q/w*D) (Nat.div_mul_le_self w E)
  have z := Nat.mul_le_mul_left (2*D*E) (Nat.mod_lt q hw).le
  have u := Nat.mul_le_mul_right E (Nat.div_mul_le_self q w)
  apply (Nat.le_div_iff_mul_le hd).mpr
  apply Nat.le_of_mul_le_mul_right _ pe
  nlinarith only [x,y,z,u]

theorem transfer (good : Tests C D q)
    (count : q/w * (w/E) + 2*(q%w) ≤ q/D)
    (fee : cost q (C*q) ≤ cost w (B*w)) : Tests B E w := by
  by_contra bad
  have p := offer_add (product_count (from_bad bad fee) (q/w)) (tail (q%w) _)
  rw [Nat.div_add_mod' q w] at p
  exact impossible good count le_rfl p

theorem pull (hd : 0 < D) (he : D < E) (hw : 0 < w)
    (lo : 2*D*E*w ≤ q) (good : Tests C D q) :
    ∃ B, B*w ≤ 2*(C+6)*q ∧ Tests B E w := by
  have pe := hd.trans he
  have wq : w ≤ q := (Nat.le_mul_of_pos_left _ (by positivity : 0 < 2*D*E)).trans lo
  have upper : (q/w+1)*w ≤ 2*q := by
    rw [Nat.succ_mul]
    have := Nat.div_mul_le_self q w
    omega
  have lower : q ≤ (q/w+1)*w := by
    rw [Nat.succ_mul]
    have := Nat.div_add_mod' q w
    have := Nat.mod_lt q hw
    omega
  refine ⟨(C+6)*(q/w+1),?_,transfer good (room hd he hw lo) ?_⟩
  · nlinarith only [Nat.mul_le_mul_left (C+6) upper]
  · unfold cost
    nlinarith only [Nat.mul_le_mul_left (C+6) lower,Nat.zero_le w]

def Uniform (a b E : ℕ) : Prop :=
  ∃ K : ℕ, ∀ w : ℕ, 0 < w → ∃ B : ℕ, (B*w)^b ≤ K*w^a ∧
    Tests B E w ∧ ¬ RootedPrice.Fit (B+5) E w

theorem spread (hd : 0 < D) (he : D < E)
    (h : ∀ᶠ Y : ℕ in atTop, ∃ q, Y ≤ q ∧ q^b ≤ Y^a ∧ Tests C D q) :
    Uniform a b E := by
  obtain ⟨u,hu⟩ := eventually_atTop.mp h
  let L := max u (2*D*E)
  refine ⟨(2*(C+6))^b*L^a,?_⟩
  intro w hw
  obtain ⟨q,lo,hi,test⟩ := hu (L*w)
    ((le_max_left _ _).trans (Nat.le_mul_of_pos_right L hw))
  have large := (Nat.mul_le_mul_right w (le_max_right u (2*D*E))).trans lo
  obtain ⟨B,bound,ok⟩ := pull hd he hw large test
  refine ⟨B,?_,ok,blocks hw ok⟩
  calc
    _ ≤ (2*(C+6)*q)^b := Nat.pow_le_pow_left bound b
    _ = (2*(C+6))^b*q^b := mul_pow _ _ _
    _ ≤ (2*(C+6))^b*(L*w)^a := Nat.mul_le_mul_left _ hi
    _ = _ := by rw [mul_pow L w, mul_assoc]

theorem rational :
    ∃ D : ℕ, 0 < D ∧ ∀ E : ℕ, D < E → ∀ a b : ℕ, 1015*b < 187*a → Uniform a b E := by
  obtain ⟨C,D,J,hd,_,h⟩ := Integer.rational
  refine ⟨D,hd,?_⟩
  intro E he a b ratio
  apply spread (C := C) hd he
  filter_upwards [h a b ratio] with Y hit
  obtain ⟨k,_,ok,lo,hi⟩ := hit 0
  exact ⟨_,lo,hi,ok⟩

theorem seventh : ∃ E : ℕ, 0 < E ∧ Uniform 38 7 E := by
  obtain ⟨D,hd,h⟩ := rational
  exact ⟨D+1,by omega,h _ (by omega) _ _ (by decide)⟩

end PrimeOrb.Every
end
#print axioms PrimeOrb.Every.room
#print axioms PrimeOrb.Every.transfer
#print axioms PrimeOrb.Every.pull
#print axioms PrimeOrb.Every.spread
#print axioms PrimeOrb.Every.rational
#print axioms PrimeOrb.Every.seventh


/-!
# From intervals before division to intervals after division

A uniform block of even patch inputs gives a whole block of integer
widths, with room for both endpoints and the common divisor. The
logarithmic estimate uses only natural number inequalities.
-/
namespace PrimeOrb.Bands
open Filter
set_option maxHeartbeats 1300000
set_option maxRecDepth 5800
variable {L U J k n t X Y a b R : ℕ}

theorem exact_index (hj : 2 ≤ J) :
    2*((t*J+1)/2)/J = t := by
  have hj' : 0 < J := by omega
  have a : t ≤ 2*((t*J+1)/2)/J :=
    (Nat.le_div_iff_mul_le hj').mpr (by omega)
  have b : 2*((t*J+1)/2)/J < t+1 := by
    rw [Nat.div_lt_iff_lt_mul hj',Nat.succ_mul t J]
    omega
  omega

def first (k J : ℕ) := 2^(k+1)/J+1

theorem first_above (hj : 0 < J) : 2^(k+1) < first k J * J := by
  unfold first
  rw [Nat.succ_mul]
  have := Nat.div_add_mod' (2^(k+1)) J
  have := Nat.mod_lt (2^(k+1)) hj
  omega

theorem last_below (size : J ≤ 2^(k+1)) :
    (2^n * first k J)*J ≤ 2^(k+n+2) := by
  rw [mul_assoc,first,Nat.succ_mul]
  calc
    _ ≤ 2^n * (2^(k+1)+2^(k+1)) :=
      Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.div_mul_le_self _ _) size)
    _ = _ := by
      rw [← mul_two,← pow_succ,← pow_add]
      congr 1
      omega

theorem recover {P : ℕ → Prop} (hj : 2 ≤ J) (size : J ≤ 2^(k+1))
    (h : ∀ w, 2^k ≤ w → w ≤ 2^(k+n+1) → P (2*w/J))
    (lo : first k J ≤ t) (hi : t ≤ 2^n*first k J) : P t := by
  have fromLeft := (first_above (k := k) (by omega : 0 < J)).trans_le
    (Nat.mul_le_mul_right J lo)
  have fromRight := (Nat.mul_le_mul_right J hi).trans (last_below size)
  rw [pow_succ] at fromLeft
  rw [show k+n+2 = (k+n+1)+1 by omega,pow_succ] at fromRight
  have ok := h ((t*J+1)/2) (by omega) (by omega)
  rwa [exact_index hj] at ok

theorem expense (hL : 0 < L) (ratio : U*b < L*a)
    (late : U*b*L + L*J*a ≤ X) (up : L*R ≤ X+L) (bound : k ≤ U*R) :
    k*b + J*a ≤ X*a := by
  apply Nat.le_of_mul_le_mul_left _ hL
  calc
    _ ≤ L * (U*R*b + J*a) :=
      Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.mul_le_mul_right b bound) _)
    _ = U*b*(L*R) + L*J*a := by ring
    _ ≤ U*b*(X+L) + L*J*a := Nat.add_le_add_right (Nat.mul_le_mul_left _ up) _
    _ = U*b*X + (U*b*L + L*J*a) := by ring
    _ ≤ U*b*X + X := Nat.add_le_add_left late _
    _ = (U*b+1)*X := by ring
    _ ≤ L*a*X := Nat.mul_le_mul_right X ratio
    _ = _ := by ring

def Frequent (P : ℕ → Prop) (J L U n : ℕ) : Prop :=
  ∀ᶠ R : ℕ in atTop, ∃ k, L*R ≤ k ∧ k+n+2 ≤ U*R ∧
    ∀ w, 2^k ≤ w → w ≤ 2^(k+n+1) → P (2*w/J)

def Intervals (P : ℕ → Prop) (a b n : ℕ) : Prop :=
  ∀ᶠ Y : ℕ in atTop, ∃ q, Y ≤ q ∧ (2^n*q)^b ≤ Y^a ∧
    ∀ t, q ≤ t → t ≤ 2^n*q → P t

theorem transfer {P : ℕ → Prop} (hL : 0 < L) (hj : 2 ≤ J)
    (ratio : U*b < L*a) (hits : Frequent P J L U n) :
    Intervals P a b n := by
  obtain ⟨m,hm⟩ := eventually_atTop.mp hits
  let E := U*b*L + L*J*a
  have hJ : 0 < J := by omega
  unfold Intervals
  filter_upwards [eventually_ge_atTop (2^(m*L+E+J)), eventually_gt_atTop 0] with Y hY hy
  let X := Nat.log 2 (Y*J)
  have hx : m*L+E+J ≤ X :=
    Nat.le_log_of_pow_le (by decide) (hY.trans (Nat.le_mul_of_pos_right _ hJ))
  let R := X/L+1
  have hR : m ≤ R :=
    ((Nat.le_div_iff_mul_le hL).mpr (by omega : m*L ≤ X)).trans (Nat.le_succ _)
  have hT : X < L*R := by
    unfold R
    rw [Nat.mul_succ]
    have := Nat.div_add_mod X L
    have := Nat.mod_lt X hL
    omega
  have up : L*R ≤ X+L := by
    unfold R
    rw [Nat.mul_succ]
    rw [Nat.mul_comm L]
    exact Nat.add_le_add_right (Nat.div_mul_le_self X L) _
  obtain ⟨k,lo,hi,pk⟩ := hm _ hR
  have size : J ≤ 2^(k+1) := (show J ≤ k+1 by omega).trans Nat.lt_two_pow_self.le
  have floor : 2^X ≤ Y*J := Nat.pow_log_le_self 2 (Nat.mul_pos hy hJ).ne'
  refine ⟨first k J,?_,?_,fun t l h => recover hj size pk l h⟩
  · apply Nat.le_of_mul_le_mul_right _ hJ
    exact (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (Y*J)).le.trans
      ((Nat.pow_le_pow_right (by decide) (by change X+1 ≤ k+1; omega)).trans
        (first_above hJ).le)
  · have r : 2^n*first k J ≤ 2^(k+n+2)/J :=
      (Nat.le_div_iff_mul_le hJ).mpr (last_below size)
    exact (Nat.pow_le_pow_left r b).trans (Spacing.power hJ
      (expense hL ratio (by change E ≤ X; omega) up hi) floor)

end PrimeOrb.Bands
#print axioms PrimeOrb.Bands.exact_index
#print axioms PrimeOrb.Bands.recover
#print axioms PrimeOrb.Bands.expense
#print axioms PrimeOrb.Bands.transfer


/-!
# Complete intervals of integer separation and nearly linear height

The scale multiplier is chosen before the separator constants. The
constants work for every slot length and every rational exponent
obeying the same budget. They need not be uniform as the rational
exponent tends to one.
-/
noncomputable section
namespace PrimeOrb.Dense
open Filter FieldTarget FieldTarget.CylinderTest
open OAI.NumberTheory.Transcendence.Tensor.Diagonal
open Schedule Slots Descent
set_option linter.concreteInstances false
set_option exponentiation.threshold 6200
set_option maxHeartbeats 1900000
set_option maxRecDepth 6000

variable {d n a b : ℕ}

theorem lower_pos (hg : Slots.gap n ≤ d) : 0 < lower d n := by
  have : 13 ≤ Slots.gap n := by unfold Slots.gap; omega
  unfold lower
  omega

theorem fixed (d : ℕ) (hd : 0 < d) :
    ∃ C D : ℕ, 0 < D ∧ ∀ n, Slots.gap n ≤ d → ∀ a b : ℕ,
      upper d n*b < lower d n*a → Bands.Intervals (Tests C D) a b n := by
  obtain ⟨x,hx,eq⟩ := choose_parameter ((Two.size+1)*d)
  obtain ⟨K,hK,h⟩ := Slots.windows d hd x hx eq
  let M := 12000*K+3
  let p := parameters x hx K M hK
  obtain ⟨C,D,hD,atWidth⟩ := failed_patch K p.L p.H
  obtain ⟨u,hu⟩ := eventually_atTop.mp atWidth
  have hj : 2 ≤ divisor K := by
    have hv : 0 < 4*K := by omega
    exact Nat.succ_le_succ (Nat.mul_pos hv hv)
  refine ⟨C,D,hD,?_⟩
  intro n hn a b ratio
  apply Bands.transfer (lower_pos hn) hj ratio
  unfold Bands.Frequent
  filter_upwards [h M, eventually_ge_atTop u] with R all late
  obtain ⟨k,lo,hi,none⟩ := all n hn
  refine ⟨k,lo,hi,?_⟩
  intro w hw he
  have le : u ≤ 2*w := calc
    _ ≤ R := late
    _ ≤ lower d n*R := Nat.le_mul_of_pos_left _ (lower_pos hn)
    _ ≤ k := lo
    _ ≤ 2^k := Nat.lt_two_pow_self.le
    _ ≤ w := hw
    _ ≤ 2*w := by omega
  apply hu _ le
  exact none w hw he

theorem scale (n : ℕ) (ba : b < a) :
    ∃ d : ℕ, 0 < d ∧ Slots.gap n ≤ d ∧ upper d n*b < lower d n*a := by
  let d := Slots.gap n*(2*a+3*b+1)
  have hg : 0 < Slots.gap n := by unfold Slots.gap; omega
  have hd : Slots.gap n ≤ d := Nat.le_mul_of_pos_right _ (by omega)
  refine ⟨d,hg.trans_le hd,hd,?_⟩
  have e : 2*Slots.gap n*a + 3*Slots.gap n*b < d := by unfold d; nlinarith only [hg]
  have b₁ := Nat.mul_le_mul_left (1000*d) (show b+1 ≤ a from ba)
  unfold lower upper
  rw [Nat.sub_mul,Nat.add_mul]
  rw [Nat.mul_succ] at b₁
  omega

theorem intervals (n : ℕ) (ba : b < a) :
    ∃ C D : ℕ, 0 < D ∧ Bands.Intervals (Tests C D) a b n := by
  obtain ⟨d,hd,hg,r⟩ := scale n ba
  obtain ⟨C,D,hD,h⟩ := fixed d hd
  exact ⟨C,D,hD,h n hg a b r⟩

theorem block (H : ℕ) (ba : b < a) :
    ∃ C D : ℕ, 0 < D ∧ ∀ᶠ Y : ℕ in atTop, ∃ q,
      Y ≤ q ∧ (H*q)^b ≤ Y^a ∧
      ∀ t, q ≤ t → t ≤ H*q → Tests C D t ∧ ¬ RootedPrice.Fit (C+5) D t := by
  obtain ⟨C,D,hD,h⟩ := intervals H ba
  refine ⟨C,D,hD,?_⟩
  unfold Bands.Intervals at h
  filter_upwards [h,eventually_gt_atTop 0] with Y hit hy
  obtain ⟨q,lo,hi,all⟩ := hit
  have ub := Nat.mul_le_mul_right q (show H ≤ 2^H from Nat.lt_two_pow_self.le)
  refine ⟨q,lo,(Nat.pow_le_pow_left ub b).trans hi,?_⟩
  intro t l r
  have u := all t l (r.trans ub)
  exact ⟨u,blocks ((hy.trans_le lo).trans_le l) u⟩

theorem every (ba : b < a) :
    ∃ D : ℕ, 0 < D ∧ ∀ E : ℕ, D < E → Every.Uniform a b E := by
  obtain ⟨C,D,hD,h⟩ := intervals 0 ba
  refine ⟨D,hD,?_⟩
  intro E he
  apply Every.spread (C := C) hD he
  unfold Bands.Intervals at h
  filter_upwards [h] with Y hit
  obtain ⟨q,lo,hi,ok⟩ := hit
  rw [pow_zero,one_mul] at hi ok
  exact ⟨q,lo,hi,ok q le_rfl le_rfl⟩

theorem near_linear (b : ℕ) :
    ∃ E K : ℕ, 0 < E ∧ ∀ w : ℕ, 0 < w → ∃ B : ℕ,
      (B*w)^b ≤ K*w^(b+1) ∧ Tests B E w ∧ ¬ RootedPrice.Fit (B+5) E w := by
  obtain ⟨D,_,h⟩ := every (Nat.lt_succ_self b)
  obtain ⟨K,hK⟩ := h (D+1) (Nat.lt_succ_self _)
  exact ⟨D+1,K,Nat.succ_pos _,hK⟩

theorem example100 :
    ∃ C D : ℕ, 0 < D ∧ ∀ᶠ Y : ℕ in atTop, ∃ q,
      Y ≤ q ∧ (100*q)^100 ≤ Y^101 ∧
      ∀ t, q ≤ t → t ≤ 100*q → Tests C D t ∧ ¬ RootedPrice.Fit (C+5) D t :=
  block 100 (by decide)

end PrimeOrb.Dense
end
#print axioms PrimeOrb.Dense.fixed
#print axioms PrimeOrb.Dense.scale
#print axioms PrimeOrb.Dense.intervals
#print axioms PrimeOrb.Dense.block
#print axioms PrimeOrb.Dense.every
#print axioms PrimeOrb.Dense.near_linear
#print axioms PrimeOrb.Dense.example100


/-!
# The integer test against the rational ticket

I use the mask normalization from OpenAI math, Schanuel/TensorPrice,
revision 0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.
The count follows RootedPrice.direct. The annihilator goes straight
from a cylinder list to a rational dual vector. The modular approximation
is still used earlier in the construction of the separating widths.
-/
noncomputable section
namespace PrimeOrb.Direct
open OAI.NumberTheory.Transcendence Tensor Schanuel.TensorPrice
open WireGeometry Diagonal Crossing Filter FieldTarget FieldTarget.AxisTables
open scoped Classical Pointwise
set_option maxHeartbeats 1400000
set_option maxRecDepth 6000

variable {C D w : ℕ}

/-- At this width, the ticket would have to ignore an admissible
integer test. Reindexing is a permutation of the middle two sites. -/
theorem ticket (ok : CylinderTest.Tests C D w) (c b : ℝ)
    (ht : ((C*w:ℕ):ℝ) ≤ c) (hc : b ≤ ((w/D:ℕ):ℝ)) :
    ¬ DualBound (Words alphabet w) c b ((cross 1).obj ^ w) := by
  intro dual
  let I := (cross w).X
  let e : I ≃ CylinderTest.Quad w :=
    Equiv.prodProdProdComm (Label w) (Label w) (Label w) (Label w)
  obtain ⟨W,card,mem,test⟩ := dual I (cross w).lay (cross w).val (pair_pow _ _ _ _ _).symm
  have bound : W.card ≤ 2 ^ (w/D) := by
    have hx := card.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) hc)
    rw [Real.rpow_natCast] at hx
    exact_mod_cast hx
  choose t bin cols using fun v : W => tables (mem v v.2)
  let σ := (Fintype.equivFin (↥W)).symm
  obtain ⟨f,small,zero,pos⟩ := ok _ (fun j => t (σ j))
    (by rw [Fintype.card_coe]; exact bound) (fun j => bin _)
  have short (x : I) : ShortEntry c (f (e x) : ℚ) := by
    apply ShortEntry.int
    apply le_trans _ (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) ht)
    rw [Real.rpow_natCast]
    exact_mod_cast small (e x)
  have ann (v) (hv : v ∈ W) : ∑ x : I, (f (e x) : ℚ) * v x = 0 := by
    let j : W := ⟨v,hv⟩
    obtain ⟨k,eq⟩ := σ.surjective j
    have z := zero k
    change ∑ x, f x * CylinderTest.read (t (σ k)) x = 0 at z
    rw [eq, ← e.sum_comp (fun x => f x * CylinderTest.read (t j) x)] at z
    have val : v = fun x => (CylinderTest.read (t j) (e x) : ℚ) := funext (cols j)
    rw [val]
    dsimp only
    exact_mod_cast z
  have y : (cross w).val = fun x => (CylinderTest.target (e x) : ℚ) := by
    funext x
    change wire _ ℚ x.1 * wire _ ℚ x.2 = _
    by_cases h : x.1.1 = x.1.2 <;>
      simp [wire, CylinderTest.target, e, Equiv.prodProdProdComm, h]
  have cancel := test _ short ann
  rw [y] at cancel
  dsimp only at cancel
  apply pos
  rw [← e.sum_comp (fun x => f x * CylinderTest.target x)]
  exact_mod_cast cancel

theorem denied (hD : 0 < D) (hw : 2*D ≤ w) (ok : CylinderTest.Tests C D w) :
    ¬ DualBound (Words alphabet w) (((C+1:ℕ):ℝ)*w)
      (((2*D:ℕ):ℝ)⁻¹*w) ((cross 1).obj ^ w) := by
  apply ticket ok
  · rw [Nat.cast_mul]
    gcongr
    exact Nat.le_succ _
  · have bound : w ≤ (w/D) * (2*D) := by
      have h₁ := Nat.mod_lt w hD
      have h₂ := Nat.mod_add_div w D
      rw [mul_left_comm, Nat.mul_comm (w / D)]
      omega
    have d : (0 : ℝ) < ((2*D:ℕ):ℝ) := by positivity
    rw [inv_mul_le_iff₀ d, mul_comm]
    exact_mod_cast bound

theorem cannot_buy (s : CylinderTest.Separation) :
    ¬ AsymptoticSpan (cross 1).obj stock := by
  obtain ⟨C,D,hD,h⟩ := s
  intro buy
  obtain ⟨B,_,hb,late⟩ := buy.mask live receives ((C+1:ℕ):ℝ) (by positivity)
    (((2*D:ℕ):ℝ)⁻¹) (by positivity)
  obtain ⟨w,ok,hw,dual⟩ := (h.and_eventually ((eventually_ge_atTop (2*D)).and late)).exists
  rw [one_mul, zero_add] at dual
  apply denied hD hw ok
  intro X _ L T eq
  obtain ⟨W,card,mem,test⟩ := dual X L T eq
  exact ⟨W,card,fun v h => words_mono hb (mem v h),test⟩

theorem separation : CylinderTest.Separation := by
  obtain ⟨C,D,hD,h⟩ := Dense.intervals 7 (show 100 < 101 by decide)
  refine ⟨C,D,hD,?_⟩
  intro away
  obtain ⟨u,hu⟩ := eventually_atTop.mp away
  unfold Bands.Intervals at h
  obtain ⟨Y,hit,late⟩ := (h.and (eventually_ge_atTop u)).exists
  obtain ⟨q,lo,_,ok⟩ := hit
  exact hu q (late.trans lo) (ok q le_rfl (Nat.le_mul_of_pos_left _ (by decide)))

theorem failure : Four.Failure := fun h => cannot_buy separation (h.buy rfl)

theorem square : Four.Square := Four.failure_iff_square.mp failure

theorem pair : type_of% (@OrbArithmetic.price_pair) := Four.pair (Four.of_failure failure)

theorem statement : _root_.ExtendedRiemannHypothesis.Statement := Four.of_order_failure failure

end PrimeOrb.Direct
end
#print axioms PrimeOrb.Direct.ticket
#print axioms PrimeOrb.Direct.denied
#print axioms PrimeOrb.Direct.cannot_buy
#print axioms PrimeOrb.Direct.separation
#print axioms PrimeOrb.Direct.failure
#print axioms PrimeOrb.Direct.square
#print axioms PrimeOrb.Direct.pair
#print axioms PrimeOrb.Direct.statement
