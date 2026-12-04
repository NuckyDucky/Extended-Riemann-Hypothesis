import Lake.Check.Compare
import Lake.Check.Axioms

/-! The official Lean 4.35 Lake comparison on authenticated, pre-exported data.
The workflow runs the official export kernel as a separate process. -/

open Lean

namespace QuarticExportData

def theoremTargets : Array Name := #[
  `QuarticKernel.portedOriginal_actual_checked_shells_kernel,
  `QuarticKernel.portedOriginal_actual_cells_kernel,
  `QuarticKernel.portedOriginal_actual_quartic_certificate_kernel,
  `QuarticKernel.portedOriginal_verified_quartic_direction_kernel,
  `QuarticKernel.portedOriginal_verified_quartic_zero_on_line_kernel,
  `QuarticKernel.portedOriginal_direct_mellin_reading,
  `QuarticUseCheck.portedOriginal_right_reading,
  `QuarticUseCheck.portedOriginal_left_reading,
  `QuarticUseCheck.portedOriginal_center_reading,
  `QuarticUseCheck.portedOriginal_opposite_readings,
  `SuperZeta.QuarticStageAxes.portedOriginal_verified_stage_chain,
  `SuperZeta.QuarticHeightAssembly.portedOriginal_spectral_matches_on_line_of_cofinal_counts,
  `SuperZeta.QuarticHeightAssembly.portedOriginal_field_strip_rh_of_ring_localization,
  `SuperZeta.QuarticCrossAnalysis.portedOriginal_outer_circle_cross_analysis
]

def allowedAxioms : Array Name := #[`propext, `Quot.sound, `Classical.choice]

def primitiveTargets : Array Name := #[
  `Nat.add, `Nat.sub, `Nat.mul, `Nat.pow, `Nat.gcd, `Nat.div, `Nat.mod, `Nat.beq, `Nat.ble,
  `Nat.land, `Nat.lor, `Nat.xor, `Nat.shiftLeft, `Nat.shiftRight, `String.ofList, `Char.ofNat,
  `List, `eagerReduce, `Nat, `String, `String.mk, `Char, `optParam, `autoParam, `semiOutParam, `outParam
]

def quotientTargets : Array Name := #[`Quot, `Quot.mk, `Quot.lift, `Quot.ind]

def readExport (path : System.FilePath) : IO LeanExport.ExportedEnv :=
  IO.FS.withFile path .read fun handle =>
    LeanExport.parseStream (IO.FS.Stream.ofHandle handle)

def compare (challenge solution : LeanExport.ExportedEnv) (targets : Array Name) : Except String Unit := do
  for name in quotientTargets do
    let some (original@(.quotInfo _)) := challenge.constMap[name]?
      | throw s!"Missing original quotient primitive: {name}"
    let some (ported@(.quotInfo _)) := solution.constMap[name]?
      | throw s!"Missing solution quotient primitive: {name}"
    unless original == ported do throw s!"Quotient primitive differs: {name}"
  Lake.Check.compareAt challenge solution (targets ++ allowedAxioms) #[] primitiveTargets
  Lake.Check.checkAxioms solution targets #[] allowedAxioms

end QuarticExportData

def main (args : List String) : IO Unit := do
  let [challengePath, solutionPath] := args
    | throw (IO.userError "Expected the authenticated challenge and solution NDJSON paths")
  let challenge ← QuarticExportData.readExport challengePath
  let solution ← QuarticExportData.readExport solutionPath
  IO.ofExcept <| QuarticExportData.compare challenge solution QuarticExportData.theoremTargets
  IO.println s!"QUARTIC_EXPORT_STATEMENTS_AND_AXIOMS_OK {QuarticExportData.theoremTargets.size}"
