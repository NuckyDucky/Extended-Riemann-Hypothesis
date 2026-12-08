import FormalTargets.SzpiroConjecture
import FormalTargets.SzpiroConjectureSharp

set_option autoImplicit false
noncomputable section
namespace FormalTargetResearch

def kodairaEquiv : SzpiroConjecture.Corollaries.ConductorCount.KodairaSymbol ≃ SzpiroConjectureSharp.Corollaries.ConductorCount.KodairaSymbol where
  toFun C := match C with
    | .typeI n => .typeI n
    | .typeII => .typeII
    | .typeIII => .typeIII
    | .typeIV => .typeIV
    | .typeIStar n => .typeIStar n
    | .typeIVStar => .typeIVStar
    | .typeIIIStar => .typeIIIStar
    | .typeIIStar => .typeIIStar
  invFun C := match C with
    | .typeI n => .typeI n
    | .typeII => .typeII
    | .typeIII => .typeIII
    | .typeIV => .typeIV
    | .typeIStar n => .typeIStar n
    | .typeIVStar => .typeIVStar
    | .typeIIIStar => .typeIIIStar
    | .typeIIStar => .typeIIStar
  left_inv := by intro C; cases C <;> rfl
  right_inv := by intro C; cases C <;> rfl

theorem kodaira_component_count (C : SzpiroConjecture.Corollaries.ConductorCount.KodairaSymbol) : SzpiroConjectureSharp.Corollaries.ConductorCount.KodairaSymbol.componentCount (kodairaEquiv C) = SzpiroConjecture.Corollaries.ConductorCount.KodairaSymbol.componentCount C := by cases C <;> rfl

#print axioms kodairaEquiv
#print axioms kodaira_component_count

end FormalTargetResearch
