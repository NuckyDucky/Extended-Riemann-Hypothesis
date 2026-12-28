/- Private Lean 4.37 adaptation of OAI.NumberTheory.Transcendence.Arith.CFT.GalLocal.
OpenAI math 0a7d702ba75db81ba09de7600adeefcd637588c1. Apache 2.0. See classical/LICENSE.
Private import names. See classical/sources.tsv. -/
module

public import ClassicArithLocalPointed
public import OAI.NumberTheory.Transcendence.Arith.CFT.Char

/-!
# Finite places and Galois characters
Shared definitions with Gross. Frobenius existence and independence results elsewhere.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence

namespace Arith.CFT.Char

open Classical
open scoped Local

variable {K : IntermediateField ℚ ℂ} [NumberField K] (χ : GalChar K) (v : FinPlace K)

/-- Unramified at v. -/
def IsUnramified : Prop :=
  inertiaGroup v ≤ χ.ker

/-- Split (locally trivial) at v. -/
def Split : Prop :=
  decompGroup v ≤ χ.ker

/-- Value on arithmetic Frobenius if unramified, else zero. -/
def atPrime : qbar :=
  if χ.IsUnramified v then χ (arithFrob v) else 0

@[simp] theorem atPrime_ne_zero_iff : χ.atPrime v ≠ 0 ↔ χ.IsUnramified v := by
  simp [atPrime]

variable {χ v}

theorem Split.isUnramified (h : χ.Split v) : χ.IsUnramified v :=
  (inertiaAt_le_decompAt K _).trans h

theorem Split.atPrime_eq_one (h : χ.Split v) : χ.atPrime v = 1 := by
  rw [atPrime, ite_eq_left h.isUnramified]
  exact h (arithFrobAt_mem_decompAt K _)

end Arith.CFT.Char

end OAI.NumberTheory.Transcendence
