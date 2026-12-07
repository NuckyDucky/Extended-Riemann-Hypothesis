# Spectral declaration-auditor memory repair

This is an isolated continuation of the actual imported-RH application audit.
It does not change any mathematical source or the independently accepted
18-target spectral construction receipt.

## Observed blocker

Source `c5bbff4f44405150c8f041d274a9f7a1b1caa79f`, run
[47645913062](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/actions/runs/47645913062),
job `146070809038`, completed all 838 source modules and freshly replayed
`SuperZeta.UnitSpectrum`, `SuperZeta.MellinRootPeeling`, and
`SpectralDirichletApplication`. The declaration auditor compiled, then its
execution exited `-6` after 92.2942881300005 seconds with
`lean::memory_exception` at the interpreter under `-M11000`.
No completed application graph or actual positive-control acceptance was issued.
The old log has no phase markers, so it does not identify the allocation phase.

## Bounded changes

`SpectralDependencyAudit.lean` marks declaration names when enqueued, avoiding
an edge-occurrence-sized work queue. Every original edge and label remains in
the graph, including duplicate type/value edges, constructors and recursor
reductions. Discovery order and shortest-path policy remain the same.

The complete report is written one graph node at a time into a `.partial`
file. The final report pathname appears only after the entire report is
flushed. The full target reports, exact printed types, raw type expressions,
definition bodies, boundary declarations, imported-module flags and every
graph node/edge remain in the JSON schema. A complete failed-policy report is
still diagnostic only; the unchanged Python acceptance runner rejects it.

Flushed phase markers record graph construction, each target, serialization,
and Linux `VmRSS`/`VmHWM`. These observations will distinguish import failure
before the command starts from later graph/report allocation. No measured
memory improvement or successful full application audit is claimed in advance.

`source_guard.py` authenticates the original builder, runner, source auditor
and serial source builder. It verifies byte-identical target/edge policy,
reachability, exact target reporting, axiom traversal/cache comparison, and
the original dependency checkpoint verifier. At runtime the isolated directory
receives exact copies of the original builder and acceptance runner; those
tracked original files are never edited. The new workflow's path filters do
not trigger either historical spectral workflow.

## Exact reusable input

The input is compilation-only and never supplies a new acceptance verdict.

| Item | Exact identity |
| --- | --- |
| Source run / attempt | `47645913062` / `1` |
| Source commit | `c5bbff4f44405150c8f041d274a9f7a1b1caa79f` |
| GitHub artifact | `15992211469`, `spectral-continued-dependencies-c5bbff4f44405150c8f041d274a9f7a1b1caa79f-1` |
| Outer ZIP bytes / SHA-256 | `977422796` / `c53e7664601917ad5daf846abb8487da802a5e29465264fde116a6ef661584f3` |
| Inner ZIP bytes / SHA-256 | `977421281` / `1032bf0aebaf341332e0213f84cda02c5f5c3037cfb47cb9dd371a2dd8e11439` |
| Canonical checkpoint manifest SHA-256 | `290064ad547ea5d12afdcd632a9469d278bc62bb6afabe6092265f2b6ce265f9` |
| Canonical completed-record SHA-256 | `d57136860cab650645c111f1f2c67fe35624a2309718fd8aa80b2073c31930cf` |
| Complete records | `838`: 794 pinned GRH source modules, 44 registered project modules |

The original restorer checks every current source, owner, import list, compiler
flag, transitive project dependency and object/sidecar hash before installing
anything. Exactly 838 restored and planned modules are required. All three
root replays run again, and the full 19-target graph must satisfy the original
private-body, constructor, recursor, axiom and actual application-control gates.
The cap remains `-M11000`. The new job is bounded to 120 minutes, with 80 minutes
for the source/checkpoint/replay/audit driver.

## Verification order

The cheap job runs Python checkpoint rejection fixtures, protects original
source/gate hashes, compiles the isolated auditor, and compiles/executes
`MemorySmoke.lean` before any project checkpoint is downloaded. The small
fixture compares old/new traversal on cycles, duplicate roots and differently
labeled duplicate edges; checks retained private proof dependencies and
constructor/recursor edges; rejects a deliberately named forbidden type;
compares parsed streamed JSON against the complete in-memory fixture; and
injects a serialization failure to ensure no partial final report is published.
This fixture does not represent the actual imported-RH positive control.

Only GitHub Actions runs Lean. The heavy job is dependent on the complete
cheap job and binds the exact repaired auditor SHA-256 to its smoke output.
It preserves the authenticated inner checkpoint before running the driver,
and retains current objects, full reports, logs, source and failure evidence.
Partial graph reports are never acceptance receipts.
