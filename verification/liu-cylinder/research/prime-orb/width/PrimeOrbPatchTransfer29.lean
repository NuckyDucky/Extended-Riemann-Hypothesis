import OrbDirectPair
import PrimeOrbPatchGap29
import PrimeOrbRawRank29

/-!
# Which unbundled tables preserve the cylinder test?

All counts and integer separator heights keep the original quantifiers.
The two patch criteria use the original potential and incidence functions
of OpenAI math, Tensor/Diagonal/PatchUncross (Apache-2.0, revision
0a7d702ba75db81ba09de7600adeefcd637588c1).
-/

namespace PrimeOrb.PatchTransfer
open OAI.NumberTheory.Transcendence.Tensor.Diagonal
open RawWitness PatchGap

variable {k N : ℕ}

def forget (t : Crossing.Term k) : Raw k :=
  ⟨t.u, t.v, t.t₁, t.t₂, t.t₃, t.t₄⟩

def pack (t : Raw k) (h : t.u + t.v ≤ k) : Crossing.Term k :=
  ⟨t.u, t.v, h, t.t₁, t.t₂, t.t₃, t.t₄, 0⟩

def restricted (C D : ℕ) (P : Raw k → Prop) : Prop :=
  ∀ (r : ℕ) (t : Fin r → Raw k), r ≤ 2^(k/D) →
    (∀ j, Binary (t j)) → (∀ j, P (t j)) → Separates C t

theorem target_eq (x : Quad k) :
    FieldTarget.CylinderTest.target x = target x := by
  unfold FieldTarget.CylinderTest.target target
  split_ifs <;> rfl

theorem transfer (C D : ℕ) (P : Raw k → Prop)
    (ok : ∀ t, P t ↔ t.u + t.v ≤ k) :
    FieldTarget.CylinderTest.Tests C D k ↔ restricted C D P := by
  constructor
  · intro legal r t hr ht hp
    let s (j : Fin r) := pack (t j) ((ok _).mp (hp j))
    obtain ⟨f,hf,hz,ne⟩ := legal r s hr (fun j => ht j)
    refine ⟨f,hf,?_,?_⟩
    · exact hz
    · simpa only [target_eq] using ne
  · intro raw r t hr ht
    have h (j : Fin r) : P (forget (t j)) := by
      apply (ok _).mpr
      cases t j with
      | mk u v budget a b c d e => exact budget
    obtain ⟨f,hf,hz,ne⟩ := raw r (fun j => forget (t j)) hr (fun j => ht j) h
    refine ⟨f,hf,?_,?_⟩
    · exact hz
    · simpa only [target_eq] using ne

def keeps_load (q : Patch.Quad N) (core : ℕ → ℕ) (t : Raw k) : Prop :=
  ∀ i, core i + (t.u * q.horiz (Patch.inc i) + t.v * q.vert (Patch.inc i)) ≤
       core i + k * q.cross (Patch.inc i)

def keeps_energy (t : Raw k) : Prop :=
  ∀ {n : ℕ} (p : Patch.Quad n),
    t.u * p.horiz Patch.potential + t.v * p.vert Patch.potential ≤ k * p.cross Patch.potential

theorem tests_load (C D k : ℕ) (q : Patch.Quad N) (core : ℕ → ℕ) :
    FieldTarget.CylinderTest.Tests C D k ↔
      restricted (k := k) C D (keeps_load q core) :=
  transfer C D _ fun _ => load_iff q core

theorem tests_energy (C D k : ℕ) :
    FieldTarget.CylinderTest.Tests C D k ↔
      restricted (k := k) C D keeps_energy :=
  transfer C D _ fun t => universal_iff k t.u t.v

def at_one_placement (t : Raw k) : Prop :=
  t.u * (placement k).horiz Patch.potential + t.v * (placement k).vert Patch.potential ≤
    k * (placement k).cross Patch.potential

/-- The gaps 1,1,2k+1,2k+1 detect every overspend at this width. -/
theorem single_iff (t : Raw k) : at_one_placement t ↔ t.u + t.v ≤ k := by
  constructor
  · intro h
    exact Nat.le_of_not_gt (fun e => (Nat.not_lt_of_ge h) (increase e))
  · intro h
    exact (universal_iff k t.u t.v).mpr h (placement k)

theorem tests_one (C D k : ℕ) :
    FieldTarget.CylinderTest.Tests C D k ↔
      restricted (k := k) C D at_one_placement :=
  transfer C D _ single_iff

/-- Nonincrease for every placement recovers the stronger drop for each one. -/
theorem recover {t : Raw k} (h : keeps_energy t) (q : Patch.Quad N) :
    t.u * q.horiz Patch.potential + t.v * q.vert Patch.potential + 2*k ≤
      k * q.cross Patch.potential :=
  drop_two q ((universal_iff k t.u t.v).mp h)

/-- One exact crossing column at positive width forces energy to grow at
every placement. No entry bound is needed in this direction. -/
theorem exact_cost (hk : 0 < k) (t : Raw k) (h : ∀ x, read t x = target x)
    (q : Patch.Quad N) :
    k * q.cross Patch.potential <
      t.u * q.horiz Patch.potential + t.v * q.vert Patch.potential := by
  obtain ⟨hu, hv⟩ := exact_widths t h
  exact both_large q hk hu hv

end PrimeOrb.PatchTransfer

#print axioms PrimeOrb.PatchTransfer.tests_load
#print axioms PrimeOrb.PatchTransfer.tests_energy
#print axioms PrimeOrb.PatchTransfer.tests_one
#print axioms PrimeOrb.PatchTransfer.recover
#print axioms PrimeOrb.PatchTransfer.exact_cost
