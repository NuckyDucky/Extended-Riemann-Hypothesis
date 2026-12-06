import Lean

/-!
Declaration-level provenance for the spectral construction and its RH application.

This is an audit metaprogram, not a replacement mathematical proof. The driver
must remain a legacy (non-`module`) file. At the pinned Lean 4.35 revision that
loads all transitive imports at OLeanLevel.private, retaining theorem bodies.
An explicit visibility check below refuses an environment that cannot support
the promised proof-term traversal. No axiom-dependency cache is used to build
the graph; the cache is compared with the independently traversed axiom set.
-/

open Lean Elab Command

namespace SpectralDependencyAudit

def coreTargets : Array Name := #[
  `SuperZeta.Spectrum.determinant_hasSum,
  `SuperZeta.Spectrum.newton_convolution,
  `SuperZeta.Spectrum.first_four_unit_coupling_traces,
  `SuperZeta.UnitSpectrum.determinant_product,
  `SuperZeta.UnitSpectrum.root_hasSum,
  `SuperZeta.UnitSpectrum.continuation_analytic,
  `SuperZeta.UnitSpectrum.equality_iff_riemann_zero,
  `SuperZeta.UnitSpectrum.difference_order,
  `SuperZeta.CorrectionHighBand.reference_bound,
  `SuperZeta.CorrectionHighBand.relative_error,
  `SuperZeta.CorrectionHighBand.nonzero,
  `SuperZeta.MellinRootPeeling.angle_order,
  `SuperZeta.MellinRootPeeling.finite_decomposition,
  `SuperZeta.MellinRootPeeling.relative_error_bound,
  `SuperZeta.MellinRootPeeling.recover_each_root,
  `SuperZeta.MellinRootPeeling.residual_shift_limit,
  `SuperZeta.MellinRootPeeling.read_residual,
  `SuperZeta.MellinRootPeeling.recover_from_mellin_alone
]

def definitionsToPrint : Array Name := #[
  `SuperZeta.UnitSpectrum.squaredRoot,
  `SuperZeta.UnitSpectrum.continuation,
  `SuperZeta.Spectrum.riemannFactor,
  `SuperZeta.MellinRootPeeling.mode,
  `SuperZeta.MellinRootPeeling.residual,
  `SuperZeta.MellinRootPeeling.angleGap,
  `SuperZeta.MellinRootPeeling.boundConstant,
  `SuperZeta.MellinRootPeeling.readRoot,
  `SuperZeta.MellinRootPeeling.successiveReadings
]

def applicationTarget : Name := `AlpogeSuperZeta.spectral_contact_on_quarter_line

/-- Public theorem entry points at the pinned compact Dirichlet interface.
The proposition constants are also excluded from the core closure, which is
stricter than excluding only these theorem names. In particular, a wrapper
with an RH parameter is not silently counted as an independent construction.
-/
def forbiddenExact : Array Name := #[
  `LFunction_eq_zero_re,
  `LFunction_ne_zero_of_half_lt_re,
  `riemannHypothesis,
  `RiemannHypothesis,
  `DirichletLZerosOnLine,
  `DirichletLNonvanishingRightOfHalf
]

def forbiddenPrefixes : Array Name := #[`ERH.StableCompactDirichlet]

def requiredApplicationDependencies : Array Name := #[
  `ERH.StableCompactDirichlet.zeros_on_line,
  `LFunction_eq_zero_re
]

def allowedAxioms : Array Name := #[`propext, `Classical.choice, `Quot.sound]

def isForbidden (n : Name) : Bool :=
  forbiddenExact.contains n || forbiddenPrefixes.any (fun p => p.isPrefixOf n)

structure Edge where
  target : Name
  via : String
  deriving Inhabited

structure Graph where
  order : Array Name := #[]
  edges : NameMap (Array Edge) := {}
  deriving Inhabited

def kind (ci : ConstantInfo) : String :=
  match ci with
  | .axiomInfo _ => "axiom"
  | .defnInfo _ => "definition"
  | .thmInfo _ => "theorem"
  | .opaqueInfo _ => "opaque"
  | .quotInfo _ => "quotient-kernel-primitive"
  | .inductInfo _ => "inductive"
  | .ctorInfo _ => "constructor"
  | .recInfo _ => "recursor"

def exprEdges (e : Expr) (via : String) : Array Edge :=
  e.getUsedConstants.map fun n => { target := n, via := via }

/-- Types and proof/definition bodies both contribute edges. Include the
constructor types and recursor reductions as well; cycles are visited once.
-/
def directEdges (ci : ConstantInfo) : Array Edge := Id.run do
  let mut edges := exprEdges ci.type "type"
  if let some value := ci.value? (allowOpaque := true) then
    edges := edges ++ exprEdges value "value"
  match ci with
  | .inductInfo v =>
    edges := edges ++ v.ctors.toArray.map (fun n => { target := n, via := "constructor" })
  | .recInfo v =>
    for rule in v.rules do
      edges := edges.push { target := rule.ctor, via := "recursor-constructor" }
      edges := edges ++ exprEdges rule.rhs "recursor-rhs"
  | _ => pure ()
  return edges

def findChecked (env : Environment) (n : Name) : CommandElabM ConstantInfo := do
  match env.checked.get.find? n with
  | some ci => pure ci
  | none => throwError "Dependency audit cannot find checked declaration {n}; it refuses a partial graph."

def owner (env : Environment) (n : Name) : Name :=
  match env.getModuleIdxFor? n with
  | some idx => env.header.moduleNames[idx.toNat]?.getD env.mainModule
  | none => env.mainModule

def nameJson (n : Name) : Json := toJson n.toString
def namesJson (names : Array Name) : Json := Json.arr (names.map nameJson)

def edgeJson (e : Edge) : Json :=
  Json.mkObj [("target", nameJson e.target), ("via", toJson e.via)]

def phase (label : String) : CommandElabM Unit := do
  let usage ← liftIO <| IO.FS.readFile "/proc/self/status"
  let rows := usage.splitOn "\n" |>.filter (fun row : String =>
    row.startsWith "VmRSS:" || row.startsWith "VmHWM:")
  liftIO <| IO.println s!"SPECTRAL_AUDIT_PHASE {label} {String.intercalate " " rows}"
  liftIO do (← IO.getStdout).flush

/-- Mark names when enqueued, retaining every edge and its original ordering.
The queue is bounded by the number of distinct declarations, not edge occurrences.
-/
partial def buildGraphWith (lookup : Name → CommandElabM (Array Edge))
    (roots : Array Name) : CommandElabM Graph := do
  let mut queue : Array Name := #[]
  let mut index := 0
  let mut seen : NameSet := {}
  let mut graph : Graph := {}
  for root in roots do
    if !seen.contains root then
      seen := seen.insert root
      queue := queue.push root
  while index < queue.size do
    let n := queue[index]!
    index := index + 1
    let edges ← lookup n
    graph := { order := graph.order.push n, edges := graph.edges.insert n edges }
    for edge in edges do
      if !seen.contains edge.target then
        seen := seen.insert edge.target
        queue := queue.push edge.target
    if index % 20000 == 0 then
      phase s!"graph-progress visited={index} queued={queue.size}"
  return graph

def buildGraph (env : Environment) (roots : Array Name) : CommandElabM Graph :=
  buildGraphWith (fun n => return directEdges (← findChecked env n)) roots

/-- Serialize each graph node separately. A failed traversal leaves only the
`.partial` diagnostic; the final pathname is published after the complete flush.
-/
@[noinline] def writeGraphPartial (output : String) (fields : List (String × Json))
    (order : Array Name) (node : Name → CommandElabM Json) : CommandElabM Unit := do
  let handle ← liftIO <| IO.FS.Handle.mk (System.FilePath.mk (output ++ ".partial")) .write
  liftIO <| handle.putStr "{\n"
  for (key, value) in fields do
    liftIO <| handle.putStr ((toJson key).pretty ++ ":" ++ value.pretty ++ ",\n")
  liftIO <| handle.putStr "\"graph\":[\n"
  let mut first := true
  let mut count := 0
  for n in order do
    unless first do liftIO <| handle.putStr ",\n"
    first := false
    let value ← node n
    liftIO <| handle.putStr value.pretty
    count := count + 1
    if count % 20000 == 0 then
      phase s!"graph-write-progress nodes={count}"
  liftIO <| handle.putStr "\n]}\n"
  liftIO <| handle.flush

def writeGraphReport (output : String) (fields : List (String × Json))
    (order : Array Name) (node : Name → CommandElabM Json) : CommandElabM Unit := do
  if ← liftIO (do return ← (System.FilePath.mk output).pathExists) then
    throwError "Refusing to replace an existing dependency report: {output}."
  if fields.any (fun field => field.1 == "graph") then
    throwError "Duplicate graph field in streamed dependency report."
  writeGraphPartial output fields order node
  liftIO <| IO.FS.rename (System.FilePath.mk (output ++ ".partial")) (System.FilePath.mk output)

structure Reachability where
  order : Array Name := #[]
  seen : NameSet := {}
  predecessor : NameMap (Name × String) := {}
  deriving Inhabited

/-- Breadth-first discovery gives a shortest declaration-edge path. -/
partial def reachable (graph : Graph) (root : Name) : CommandElabM Reachability := do
  let mut result : Reachability := { order := #[root], seen := ({} : NameSet).insert root }
  let mut index := 0
  while index < result.order.size do
    let parent := result.order[index]!
    index := index + 1
    let some edges := graph.edges.find? parent
      | throwError "Incomplete dependency graph at {parent}."
    for edge in edges do
      if !result.seen.contains edge.target then
        result := {
          order := result.order.push edge.target
          seen := result.seen.insert edge.target
          predecessor := result.predecessor.insert edge.target (parent, edge.via)
        }
  return result

partial def pathJson (r : Reachability) (root target : Name) : CommandElabM Json := do
  let mut current := target
  let mut steps : List Json := []
  let mut fuel := r.order.size + 1
  while current != root do
    if fuel == 0 then
      throwError "Invalid predecessor cycle while reporting {root} -> {target}."
    fuel := fuel - 1
    let some (parent, via) := r.predecessor.find? current
      | throwError "Missing predecessor while reporting {root} -> {target}."
    steps := Json.mkObj [
      ("from", nameJson parent), ("to", nameJson current), ("via", toJson via)
    ] :: steps
    current := parent
  return Json.mkObj [
    ("root", nameJson root), ("target", nameJson target),
    ("edges", Json.arr steps.toArray)
  ]

def declarationJson (env : Environment) (n : Name) (includeValue : Bool := false) :
    CommandElabM Json := do
  let ci ← findChecked env n
  let printedType ← liftTermElabM do
    return (← Meta.ppExpr ci.type).pretty
  let printedValue ← if includeValue then
      match ci.value? (allowOpaque := true) with
      | some value => liftTermElabM do
        return toJson (← Meta.ppExpr value).pretty
      | none => pure Json.null
    else pure Json.null
  return Json.mkObj [
    ("name", nameJson n), ("module", nameJson (owner env n)),
    ("kind", toJson (kind ci)), ("type", toJson printedType),
    ("typeExpr", toJson (reprStr ci.type)), ("value", printedValue)
  ]

def targetReport (env : Environment) (graph : Graph) (root : Name)
    (isApplication : Bool) : CommandElabM (Json × Bool) := do
  let ci ← findChecked env root
  unless ci.isTheorem do
    throwError "Audit target {root} is not a theorem with a retained proof body (kind {kind ci})."
  let r ← reachable graph root
  let mut blocked : Array Json := #[]
  let mut actualAxioms : NameSet := {}
  let mut extraAxiomPaths : Array Json := #[]
  for n in r.order do
    if isForbidden n then
      blocked := blocked.push (← pathJson r root n)
    let info ← findChecked env n
    if info.isAxiom then
      actualAxioms := actualAxioms.insert n
      if !allowedAxioms.contains n then
        extraAxiomPaths := extraAxiomPaths.push (← pathJson r root n)
  let traversed := actualAxioms.toArray.qsort Name.lt
  let cached := (← collectAxioms root).qsort Name.lt
  let mut controls : Array Json := #[]
  let mut controlPassed := true
  if isApplication then
    for expected in requiredApplicationDependencies do
      if r.seen.contains expected then
        controls := controls.push (← pathJson r root expected)
      else
        controlPassed := false
        controls := controls.push (Json.mkObj [
          ("root", nameJson root), ("target", nameJson expected),
          ("missing", toJson true)
        ])
  let ok := extraAxiomPaths.isEmpty && traversed == cached &&
    (if isApplication then controlPassed else blocked.isEmpty)
  return (Json.mkObj [
    ("declaration", ← declarationJson env root),
    ("policy", toJson (if isApplication then "explicit-application-positive-control" else "independent-core")),
    ("passed", toJson ok), ("reachableDeclarationCount", toJson r.order.size),
    ("forbiddenDependencyPaths", Json.arr blocked),
    ("requiredApplicationPaths", Json.arr controls),
    ("traversedAxioms", namesJson traversed), ("cachedAxioms", namesJson cached),
    ("axiomCacheAgrees", toJson (traversed == cached)),
    ("additionalAxiomPaths", Json.arr extraAxiomPaths)
  ], ok)

def run (output : String) (includeApplication : Bool) : CommandElabM Unit := do
  phase "command-start-private-imports-loaded"
  let env := (← getEnv).setExporting false
  if env.header.isModule then
    throwError "Use a legacy audit driver without a `module` header so every transitive private proof body is loaded."
  for imp in env.header.modules do
    unless imp.importAll do
      throwError "Private proof bodies were not loaded for module {imp.module}; provenance audit cannot proceed."
  let roots := if includeApplication then coreTargets.push applicationTarget else coreTargets
  phase "graph-start"
  let graph ← buildGraph env roots
  phase s!"graph-complete declarations={graph.order.size}"
  let mut reports : Array Json := #[]
  let mut allPassed := true
  for root in roots do
    phase s!"target-start {root}"
    let (report, ok) ← targetReport env graph root (root == applicationTarget)
    reports := reports.push report
    allPassed := allPassed && ok
    phase s!"target-complete {root} passed={ok}"
  phase "definitions-start"
  let mut printedDefinitions : Array Json := #[]
  for n in definitionsToPrint do
    printedDefinitions := printedDefinitions.push (← declarationJson env n true)
  let mut boundaryNames : NameSet := {}
  for n in forbiddenExact do
    if (env.checked.get.find? n).isSome then
      boundaryNames := boundaryNames.insert n
  for n in graph.order do
    if isForbidden n then
      boundaryNames := boundaryNames.insert n
  let mut printedBoundary : Array Json := #[]
  for n in boundaryNames.toArray.qsort Name.lt do
    let ci ← findChecked env n
    printedBoundary := printedBoundary.push (← declarationJson env n ci.isDefinition)
  phase "graph-write-start"
  let node := fun n => do
    let ci ← findChecked env n
    let some edges := graph.edges.find? n
      | throwError "Internal graph entry missing at {n}."
    return Json.mkObj [
      ("name", nameJson n), ("module", nameJson (owner env n)),
      ("kind", toJson (kind ci)), ("edges", Json.arr (edges.map edgeJson))
    ]
  let fields := [
    ("schemaVersion", toJson (1 : Nat)),
    ("audit", toJson "spectral-proof-dependency-provenance"),
    ("passed", toJson allPassed),
    ("applicationControlIncluded", toJson includeApplication),
    ("allTransitivePrivateBodiesLoaded", toJson true),
    ("forbiddenExact", namesJson forbiddenExact),
    ("forbiddenPrefixes", namesJson forbiddenPrefixes),
    ("requiredApplicationDependencies", namesJson requiredApplicationDependencies),
    ("allowedAxioms", namesJson allowedAxioms),
    ("targets", Json.arr reports), ("definitions", Json.arr printedDefinitions),
    ("boundaryDeclarations", Json.arr printedBoundary),
    ("importedModules", Json.arr (env.header.modules.map fun imp => Json.mkObj [
      ("name", nameJson imp.module), ("importAll", toJson imp.importAll)
    ]))
  ]
  writeGraphReport output fields graph.order node
  phase "graph-write-complete"
  unless allPassed do
    throwError "Spectral dependency audit failed. Exact types and dependency paths were written to {output}."
  logInfo m!"SPECTRAL_DEPENDENCY_AUDIT_PASS targets={roots.size} declarations={graph.order.size} applicationControl={includeApplication}"

elab "#spectral_dependency_audit" output:str mode:ident : command => do
  let includeApplication ← match mode.getId with
    | `core => pure false
    | `with_application => pure true
    | _ => throwError "Expected `core` or `with_application`."
  -- CommandElabM stores options in its active scope, not MonadWithOptions.
  -- Lean.Elab.Command.withScope restores that scope even if the audit throws.
  withScope (fun scope =>
      { scope with opts := (scope.opts.setBool `pp.all true).set `pp.width (160 : Nat) }) do
    run output.getString includeApplication

end SpectralDependencyAudit
