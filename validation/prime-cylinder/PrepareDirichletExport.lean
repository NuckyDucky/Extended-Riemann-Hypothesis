import LeanExport.Parse
import Lean.Environment

/-! Cache the parsed text for repeated *kernel* checks. The cache is data, never an import. -/
open Lean

def main (args : List String) : IO Unit := do
  let [src, dest] := args | throw (IO.userError "Expected the NDJSON export and a scratch file.")
  let exported ← IO.FS.withFile src .read fun f => LeanExport.parseStream (.ofHandle f)
  let mut parts : Array (System.FilePath × ModuleData) := #[]
  -- Individual files must fit the Windows runtime's signed file-size limit.
  for i in [:32] do
    let names := exported.constOrder.extract (i * exported.constOrder.size / 32)
      ((i + 1) * exported.constOrder.size / 32)
    let constants := names.map fun n => exported.constMap[n]!
    parts := parts.push (⟨s!"{dest}.{i}"⟩, {
      isModule := false, imports := #[], constNames := names, constants,
      extraConstNames := #[], entries := #[] })
  saveModuleDataParts `ParsedDirichletExport parts
  IO.println s!"Parsed {exported.constOrder.size} declarations."
