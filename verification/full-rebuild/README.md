# Complete source rebuild campaign

This campaign implements the requested full rebuild: reproduce the active
proof graph from source and retain the failures that a narrower continuation
could miss. A workflow launch is not proof acceptance. The final report accepts
only after every enumerated lane and its exact checks finish successfully.

## Coverage

The immutable root configuration declares **104 libraries and 1,927 distinct
source roots**. Its default build selects only `StableResults`. The new
`registered-inventory.json` enumerates every library and every root explicitly.
The hosted matrix partitions these roots into 21 exhaustive shards of at most
96 roots. Dependencies are compiled from source in each shard. Failed shards
do not cancel other shards.

The campaign also rebuilds these integration paths:

| Lane | Fresh work and acceptance boundary |
| --- | --- |
| Foundation | All pinned Mathlib/support packages; no prior package build directories or cache downloads |
| Registered source graph | Every registered root, full declaration/axiom traversal, independent replay of every newly built ERH/GRH module |
| Hu candidate | Original authenticated textual proof source, full selected kernel reconstruction, exact original type/proof/helper/anchor checks, fresh candidate replay |
| Hu provider | Fresh differentiability compatibility proof and canonical native Hecke theorem, exact native audit and object replay |
| Axiom candidate | Original authenticated textual proof source, complete selected Axiom reconstruction, original interfaces and candidate replay |
| Axiom provider | Fresh compatibility proof and quantitative/Main entries, unchanged native semantic audits and object replays |
| Theta | All three original character stages and the new topological/full-idele stage; 58 named targets and four root replays |
| One-sided closure | All 945 original project dependencies followed by the unchanged PR179 proof attempt and its exact axiom/replay checks |
| Dottie | Fresh native providers, complete source dependency chain, original certificate stages and the PR186 finite-height bridge |

This is the active graph selected by the current registrations and integration
lanes. Historical, unused alternative source trees are not silently substituted
for active owners. A missing active source owner, compiler error, hidden axiom,
changed theorem, missing replay, or exhausted hosted budget remains a failure.

## Source identities

- Project theorem/configuration checkout: `388230f992d2b49255e26b648716bc497be9a781`.
- Existing control helpers: exact protected bytes from main
  `861e578f6a6584245425b1e1c5578b3846d94d8d` or the explicitly recorded prior
  theta/Dottie bridge commits.
- Official Lean compiler: `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`, release 4.35.0.
- Mathlib: `56a005855ea17e0b0958f73ec801ae140b0a1679`.
- GRH source package: `72fead102f663d5c7a407964a13dc0cf9d977207`.
- All other package revisions come from the byte-pinned root manifest.

Only the official pinned compiler distribution is a precompiled starting
input. Its kernel, standard library and LeanChecker are the compiler trust
boundary. Mathlib and all other library dependencies are rebuilt from their
pinned source. GRH belongs to the project graph and starts without build objects
in each lane that needs it.

The Hu/Axiom textual export is an authenticated serialized mathematical proof
source. The campaign decodes and kernel-checks its full required declarations
again, then recompiles the compatibility/native entries. It does not regenerate
that export by re-elaborating its original upstream Lean project. Old provider
objects and old success receipts cannot replace a fresh gate.

## Same-run dependency sharing

The foundation is built once, starting with absent package build directories,
using `lake --no-cache --rehash build` and
`MATHLIB_NO_CACHE_ON_UPDATE=1`. Sources are fetched directly at immutable Git
revisions; no cache-fetching Lake update hook runs.

Each consumer verifies the foundation receipt digest supplied by the producing
job. The receipt binds the repository, workflow source SHA, run ID, attempt,
exact compiler, configuration files, dependency revisions, every tracked
package source file and the full compiled object/sidecar inventory. Missing,
changed or extra artifacts and cross-run receipts are rejected. The compiled
foundation can be shared only inside this workflow execution.

ProofWidgets needs special build ordering. Mathlib's pinned configuration
rejects a fresh JS build in its dependency context. The foundation first builds
`widgetJsAll` in the pinned standalone ProofWidgets package, then builds all
support libraries. The generated JS and its Lake traces are included alongside
the authenticated object inventory and restored into their actual source-tree
locations before a registered Lake build. They are generated in this campaign;
no previous JS archive is used.

## Audits and independent replay

`FullRebuildAudit.lean` runs in a legacy caller with private bodies loaded. It
selects every declaration owned by the requested source modules and traverses
its type, proof or definition value, inductive constructors and recursor
reductions. The only permitted axioms are `propext`, `Classical.choice` and
`Quot.sound`. Ordinary theorem hypotheses remain part of the exact statements.
The hosted preflight first proves that this auditor accepts an ordinary proof
and an explicitly conditional theorem, and rejects a private extra axiom used
by a public theorem.

The registered runner does **not** treat replay of an import-only umbrella as
proof replay. The pinned `replayFromImports` routine checks the declarations
owned by its target module. The runner therefore invokes it on each actual
fresh ERH/GRH module and verifies its exact resolved object path and final hash.
The aggregate import module is used only to load all roots for the declaration
audit. Native providers and integration entries retain their own exact target
replays and statement checks.

All Lean compilation and replay take place in GitHub Actions. Local checks are
limited to Python guards, immutable source boundaries and workflow structure.

## Failures, evidence and final status

The workflow retains source inventories, commands, compiler logs, fresh objects,
private/server sidecars, native mismatch reports, stage receipts and final
acceptances for 30 days. Partial artifacts are diagnostic evidence; they are
never promoted to acceptance or fed into another clean source shard.

Each job has a bounded execution budget below GitHub's hosted job limit and
leaves time for evidence upload. A timeout is an incomplete build, not an
accepted theorem. The final report runs after failures and skipped jobs as well
as successes. It checks all 21 registered shard receipts, complete root coverage,
same-run foundation identity and every integration lane before issuing the
campaign's acceptance.

The source campaign is launched by pushing its dedicated
`audit/full-rebuild-*` branch. It does not cancel an older run automatically,
merge a pull request, or replace the main branch's previous evidence.
