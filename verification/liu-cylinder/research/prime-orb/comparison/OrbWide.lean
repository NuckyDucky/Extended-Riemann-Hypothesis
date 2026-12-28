import OrbTwo
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.HostCodec
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.DSLArithmetic
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.Bound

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
