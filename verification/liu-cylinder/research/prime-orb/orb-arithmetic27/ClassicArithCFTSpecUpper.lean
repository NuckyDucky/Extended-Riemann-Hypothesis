/- Private Lean 4.37 adaptation of OAI.NumberTheory.Transcendence.Arith.CFT.SpecUpper.
OpenAI math 0a7d702ba75db81ba09de7600adeefcd637588c1. Apache 2.0. See classical/LICENSE.
Private import names. See classical/sources.tsv. -/
module

public import ClassicArithCFTSpec
public import ClassicArithCFTField
public import OAI.NumberTheory.Transcendence.Arith.Adele.Norm

/-!
# Auxiliary assembly nodes
-/

@[expose] public section

namespace OAI.NumberTheory.Transcendence.Arith.CFT

/-- Upper bound on norm index, via estimates of L-series among other things. -/
def UpperNorm : Prop :=
  ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    [IsGalois K L], IsOpen ((Idele.normMap (algebraMap K L)).range : Set (Idele K)) →
      (Idele.diag.range ⊔ (Idele.normMap (algebraMap K L)).range).index ≤ Module.finrank K L

/-- The norm-subgroup case of existence for cyclic extensions. -/
def WeakExistence : Prop :=
  ∀ (K : IntermediateField ℚ ℂ) [NumberField K] (χ : GalChar K) (ψ : Hecke K),
    (Idele.normMap (algebraMap K χ.H)).range ≤ ψ.ker → ∃ χ' : GalChar K, Match χ' ψ

end OAI.NumberTheory.Transcendence.Arith.CFT
