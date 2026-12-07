import SpectralDependencyAudit

/-! Small memory-repair regression only. It is not the application control. -/
open Lean Elab Command SpectralDependencyAudit

namespace SpectralMemoryFixture

inductive Tree where
  | leaf : Tree
  | branch : Tree → Tree → Tree

private theorem privateProof : True := True.intro
theorem retainedPrivateProof : True := privateProof

end SpectralMemoryFixture

-- A deliberately named boundary used only for a rejection fixture.
def RiemannHypothesis : Prop := True
theorem SpectralMemoryFixture.boundaryInType : RiemannHypothesis := True.intro

namespace SpectralMemorySmoke

partial def originalGraph (lookup : Name → CommandElabM (Array Edge))
    (roots : Array Name) : CommandElabM Graph := do
  let mut queue := roots
  let mut index := 0
  let mut seen : NameSet := {}
  let mut graph : Graph := {}
  while index < queue.size do
    let n := queue[index]!
    index := index + 1
    if !seen.contains n then
      seen := seen.insert n
      let edges ← lookup n
      graph := { order := graph.order.push n, edges := graph.edges.insert n edges }
      queue := queue ++ edges.map (·.target)
  return graph

def check (condition : Bool) (message : String) : CommandElabM Unit :=
  unless condition do throwError "Memory repair smoke: {message}"

def lookup (n : Name) : CommandElabM (Array Edge) := do
  if n == `A then
    return #[{target := `B, via := "type"}, {target := `B, via := "value"},
      {target := `C, via := "constructor"}]
  if n == `B then
    return #[{target := `A, via := "value"}, {target := `C, via := "recursor-rhs"}]
  if n == `C then
    return #[{target := `C, via := "recursor-constructor"}]
  throwError "Unexpected synthetic node {n}"

def run (output : String) : CommandElabM Unit := do
  let roots := #[`A, `A, `B]
  let original ← originalGraph lookup roots
  let calls ← liftIO <| IO.mkRef (0 : Nat)
  let repaired ← buildGraphWith (fun n => do
    liftIO <| calls.modify (· + 1)
    lookup n) roots
  check (repaired.order == original.order) "BFS order changed"
  check ((← liftIO calls.get) == 3) "lookup was repeated for a duplicate name"
  for n in original.order do
    let some old := original.edges.find? n | throwError "Original fixture edge missing"
    let some new := repaired.edges.find? n | throwError "Repaired fixture edge missing"
    check (Json.arr (old.map edgeJson) == Json.arr (new.map edgeJson))
      "An edge, edge label, duplicate edge, or edge order was dropped"
  let reached ← reachable repaired `A
  check (reached.order == #[`A, `B, `C]) "Reachability order changed"
  check ((← pathJson reached `A `C) == Json.mkObj [
    ("root", nameJson `A), ("target", nameJson `C),
    ("edges", Json.arr #[Json.mkObj [
      ("from", nameJson `A), ("to", nameJson `C), ("via", toJson "constructor")]])])
    "Shortest labeled path changed"

  let node := fun n => do
    let some edges := repaired.edges.find? n | throwError "Missing synthetic graph node"
    return Json.mkObj [("name", nameJson n), ("edges", Json.arr (edges.map edgeJson))]
  let fields := [("schemaVersion", toJson (1 : Nat)),
    ("text", toJson "Unicode λ, quote \" and newline\n"), ("null", Json.null)]
  writeGraphReport output fields repaired.order node
  let parsed ← match Json.parse (← liftIO <| IO.FS.readFile (System.FilePath.mk output)) with
    | .ok value => pure value
    | .error error => throwError "Streamed JSON is invalid: {error}"
  let mut nodes := #[]
  for n in original.order do nodes := nodes.push (← node n)
  check (parsed == Json.mkObj (fields ++ [("graph", Json.arr nodes)]))
    "Streamed report is not structurally equal to the complete original report"
  let failed := output ++ ".injected-failure"
  let mut rejected := false
  try
    writeGraphReport failed fields repaired.order (fun n => do
      if n == `B then throwError "injected write failure"
      node n)
  catch _ => rejected := true
  check rejected "Injected failure was not observed"
  check (!(← liftIO (do return ← (System.FilePath.mk failed).pathExists)))
    "A partial report was published at the final pathname"
  check (← liftIO (do return ← (System.FilePath.mk (failed ++ ".partial")).pathExists))
    "Failure diagnostic was lost"

  let env := (← getEnv).setExporting false
  let proof ← findChecked env `SpectralMemoryFixture.retainedPrivateProof
  let some body := proof.value? (allowOpaque := true)
    | throwError "The fixture proof body was discarded"
  check (body.getUsedConstants.any (fun n => n != `True.intro))
    "The private fixture witness was not retained"
  let graph ← buildGraph env #[`SpectralMemoryFixture.retainedPrivateProof,
    `SpectralMemoryFixture.Tree, `SpectralMemoryFixture.Tree.rec,
    `SpectralMemoryFixture.boundaryInType]
  for n in body.getUsedConstants do
    check ((graph.edges.find? n).isSome) "A private proof dependency was dropped"
  let tree ← findChecked env `SpectralMemoryFixture.Tree
  check ((directEdges tree).any (fun e => e.via == "constructor"))
    "Constructor edges are missing"
  let recursor ← findChecked env `SpectralMemoryFixture.Tree.rec
  check ((directEdges recursor).any (fun e => e.via == "recursor-constructor"))
    "Recursor constructor edges are missing"
  let (_, safe) ← targetReport env graph `SpectralMemoryFixture.retainedPrivateProof false
  check safe "The safe retained-proof fixture was rejected"
  let (_, blocked) ← targetReport env graph `SpectralMemoryFixture.boundaryInType false
  check (!blocked) "A forbidden type dependency escaped rejection"
  phase "smoke-complete"
  logInfo "SPECTRAL_MEMORY_SMOKE_PASS graph-order all-labeled-edges private-proofs constructors recursors boundary-rejection streamed-json atomic-failure"

elab "#spectral_memory_smoke" output:str : command => run output.getString

end SpectralMemorySmoke
