import Lean

open Lean

def main : List String → IO Unit
  | [manifest] => do
    let rows ← IO.FS.lines manifest
    for row in rows do
      match row.splitOn "\t" with
      | [name, file, imports] =>
        let (header, _, messages) ← Elab.parseImports (← IO.FS.readFile file) file
        if messages.hasErrors then
          throw (IO.userError s!"Invalid source header for {name}")
        let actual := (header.toList.map (·.module.toString)).filter (· != "Init")
        let expected := (imports.splitOn " ").filter (fun item => item != "" && item != "Init")
        if actual != expected then
          throw (IO.userError s!"{name} imports {actual}, expected {expected}")
      | _ => throw (IO.userError "Expected the proof module, source path, and exact imports")
    IO.println s!"CHECKED_IMPORT_HEADERS {rows.size}"
  | _ => throw (IO.userError "Expected the path to the pinned import plan")
