# How we strengthen and test the ERH rebuild audit

This note records the review method and the evidence required before the full
source-rebuild campaign can accept. It accompanies [PR #187](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/pull/187).

## Why we expanded the declaration audit

The first campaign compiles all 1,927 registered roots across 104 libraries.
For each shard, its declaration audit starts with every declaration owned by
the requested roots and follows their type and proof dependencies. It also
replays every freshly compiled ERH/GRH module in a separate Lean process.

Review identified a distinct coverage gap: an imported project dependency can
contain an unused declaration that no requested root refers to. That
declaration is outside a traversal starting from the registered roots. A
kernel replay checks proof terms relative to their declared axioms; a separate
axiom policy must establish whether those axioms are permitted.

The strengthened driver enumerates every `.olean` emitted in the initially
empty project and GRH build directories. It imports all those modules and
selects every declaration owned by them as an audit starting point. The audit
then traverses types, values, private proof bodies, inductive constructors and
recursor reductions. Unused declarations are included. The axiom allowlist
remains exactly `propext`, `Classical.choice` and `Quot.sound`.

The requested source-root inventory is unchanged. Dependencies newly found in
the compiled-module census add checks; they cannot replace a requested root.

## Demonstrate the gap with a controlled defect

The hosted semantic controls include a small dependency containing an unused
private axiom, and a root which imports that dependency but proves an ordinary
theorem without using it. They run with the exact compiler used by the campaign.

| Control | Expected result | What it establishes |
| --- | --- | --- |
| Ordinary theorem and explicit conditional theorem | Accept | Normal assumptions in a theorem statement remain legitimate |
| Public theorem using a private extra axiom | Reject | Traversal inspects hidden proof dependencies |
| Ordinary root importing the dependency, root-only audit inventory | Accept | Demonstrates the previous inventory's blind spot |
| Same source and objects, root plus dependency audit inventory | Reject | Expanding the inventory exposes the unused private axiom |

The negative control succeeds only if the auditor reports the intended hidden
axiom. A compiler failure, crash, or arbitrary nonzero exit is insufficient.
The control runner retains the source fixtures, commands, logs and JSON audit
reports. Python tests separately exercise missing objects, duplicate owners,
changed inventories, altered companion evidence, failed replays and receipts
from another run. All Lean execution occurs in GitHub Actions.

## Require matching evidence before acceptance

For each registered shard, the following inventories must agree:

1. Every ERH/GRH module emitted by the fresh source build.
2. Every module included in the full declaration audit.
3. Every exact object independently replayed by `ReplayOne.lean`.

The receipt records the original `requestedRoots` separately from the sorted
`auditedFreshModules`. It binds the compiled-module census and declaration audit
with SHA-256 digests. The final report reads and hashes both companion files,
checks their module lists and object identities against the receipt, and
requires every originally requested root. Each replay record must contain a
successful execution and its log digest. Missing, malformed, substituted or
partial evidence prevents acceptance.

The object inventory covers each primary `.olean` together with every emitted
`.olean.private` and `.olean.server` sidecar, including dependency-only modules.
The runner rejects symbolic links, checks the complete object family after its
individual replay, and checks every family again before final acceptance.
Changed, missing or newly added sidecars therefore cannot escape merely because
their module's primary object stayed unchanged.

Independent review also tested the final report with a replay marked as failed,
a missing replay record, and malformed object or axiom collections. The earlier
aggregation compared inventory keys but did not validate each execution record.
The revised gate requires a zero exit code, no timeout, complete command and log
metadata, a valid object digest, and an absolute path for the named module.
Regression tests retain these malformed cases so that later refactoring cannot
silently restore the gap.

Replay remains a fresh process for each actual module. Replaying an import-only
umbrella would not check all imported proof declarations. The generated
umbrella therefore serves only to load the complete declaration-audit inventory.

The foundation and consumers remain bound to the same repository, run ID,
attempt, workflow source SHA, compiler and producing-job receipt digest. A
previous successful run cannot supply acceptance for newly changed code.

## Spend hosted capacity on additional coverage

The next full campaign allows up to 16 registered shards at once, alongside
the four independent integration branches. This fits the documented 20-job
GitHub Free concurrency ceiling when no other account jobs occupy slots;
actual scheduling remains subject to available capacity. The workflows keep
standard public-repository `ubuntu-24.04` runners. Each heavy Lean replay keeps
its own process and memory budget. More runner concurrency does not make one
machine's memory larger.

Small summary artifacts upload before their large compiled-object bundles.
This gives the final report and failure investigation useful evidence earlier
if a large transfer approaches a job deadline. All existing proof hypotheses,
source pins, object checks and failure conditions remain in force.

GitHub documents [standard public-runner resources](https://docs.github.com/en/actions/reference/runners/github-hosted-runners)
and [concurrency and job-duration limits](https://docs.github.com/en/actions/reference/limits).

## Preserve the running experiment

The initial clean campaign is
[run 47726225013](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/actions/runs/47726225013),
bound to commit `f32927e264e4940077d84cfdc23ae96e457d32c5`. Its preflight
passed. Its eventual result describes that exact revision and the original
declaration-audit scope.

The stronger audit has a separate compiler-only controls workflow,
[`ERH full-rebuild auditor controls`](../../.github/workflows/erh-full-rebuild-controls.yml).
This lets us test the new audit semantics while the original full rebuild
continues. Control success demonstrates that the checks behave as intended;
the strengthened full-project gate still needs a complete campaign at the new
revision. The PR stays a draft while full rebuild evidence is incomplete.

Changes can be recorded on the active PR with a `[skip actions]` commit to avoid
automatically launching another complete source rebuild. That skip is recorded
as an orchestration decision, never treated as a passed proof check. The
controls workflow uses its own `audit/dense-controls-*` branch and preserves
its own immutable run evidence.

## Recorded hosted result

The strengthened controls **passed** in
[run 47731429914](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/actions/runs/47731429914)
at commit `e764bc1f9747cd2e961b63a3f824c22e3c640e75`, attempt 1. The hosted
job passed all **62 Python guard tests** and compiled and exercised the Lean
auditor on the pinned compiler.

All four semantic outcomes in the table above matched expectations. In
particular, the root-only inventory accepted the clean theorem, while the full
inventory rejected exactly this previously unused dependency axiom:

```text
_private.UnusedDependencyControl.0.UnusedDependencyControl.dormantHole
```

The [retained artifact](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/actions/runs/47731429914/artifacts/16022091374)
contains 31 files and is 175,177 bytes. Its downloaded ZIP was independently
checked against GitHub's published SHA-256:

```text
9c11b8395611358992cdacb722ac8033519b8db9f7640f96cad02f878beba23e
```

The [committed control evidence](evidence/auditor-controls-47731429914.json)
preserves all five JSON reports, their individual file hashes, the compiler
version, command outcomes, and immutable run/artifact identities beyond the
artifact retention window. This result validates the stronger checks; the full
campaign at the strengthened revision remains a separate acceptance gate.

## Follow the arithmetic connection into a fifth theta stage

Parallel source review identified two facts already present for the actual
discriminant-23 quadratic field: its degree over `ℚ` is two, and it is totally
complex. The pinned Mathlib CM-field construction combines those facts with
the total reality of `ℚ`. The [prepared CM/Hecke stage](../theta-cm-character/README.md)
uses that construction and retains the original chosen infinite-place
embeddings when building the upstream `CMType`.

The new adapter packages the prepared continuous character as the exact
upstream `HeckeChar`. Its remaining targets identify the original finite part,
cube relation, weight, unramifiedness, prime coefficients and Euler product.
All four preceding Lean source files and their 58 target declarations retain
their original bytes and identities. The next theta execution will require
**69 named targets and five exact-root replays**.

Source guards bind the six original arithmetic/adapter inputs and the new
source by fingerprint. The runner retains both source-boundary reports and
rechecks them before final acceptance; it also requires the complete target
map, all 69 axiom-report names and the five ordered replay roots. The shared
foundation verifier, registered-module auditor and campaign report gates are
unchanged by this addition.

**Preparation result:** 24 Python checks passed across the topological,
integration and CM source-guard suites. Both guards passed against the actual
pinned inputs; the runner import, workflow YAML and preflight shell syntax
also passed. Independent review found no remaining integration issue. These
checks did not execute Lean or issue mathematical acceptance.

The original full campaign remains bound to `f32927e`. The fifth stage is
recorded with `[skip actions]` for a future complete clean execution, preserving
the current experiment. Its manifest remains explicitly source-prepared and
awaiting hosted compilation and independent replay. Actual conjugation of
ideal classes, the resulting anticyclotomic identity and later quantitative
theta estimates remain the subsequent arithmetic work.

## Incorporate actual conjugation and base-change recovery

The next bounded implementation follows the concrete route recorded during
the CM-stage source review. Two [new modules](../theta-conjugation-character/README.md)
now supply 18 prepared public declarations: actual conjugation of the integral
generator, the explicit norm-two ideal swap, inversion on all ideal classes,
the original character's anticyclotomic identity, and exact recovery by the
upstream cubic norm-one character's base change. All five preceding sources
and their 69 targets are preserved. The updated theta lane requires 87 targets
and seven separate root replays.

Independent review of the source guard found two parsing gaps before
publication: same-line attributes could hide a private axiom from its scan,
and alternate import layouts could be silently omitted. The new guard now
recognizes attributed declarations, rejects unsupported import syntax, and
compares against fixed import lists independent of manifest edits. Focused
regression fixtures cover both defects. The guard also binds all nine original
arithmetic/prior-adapter inputs and rejects source-only acceptance claims.

The three theta suites passed 51 Python checks: seven topological source
fixtures, 12 final-receipt/integration fixtures, eight CM fixtures, and 24 new
source-guard fixtures. The actual-input guards, runner import and workflow
structure passed. During isolated assembly, the unchanged guard correctly
rejected a historical shared helper; restoring the exact protected main bytes
resolved that local assembly error without altering any protected manifest.
Independent mathematical and integration reviews found no remaining concrete
source-level blocker. Hosted compilation and independent replay remain the
mathematical acceptance gates.

This expanded campaign uses a separate branch/run identity so the original
campaign can continue while the new sources and stronger audit scope are
checked. Its foundation is rebuilt and authenticated inside that new execution;
no result or object from the original run is relabeled. The next mathematical
boundary is the quantitative theta estimate and its match to the sextic
remainder.

## Findings after the original dependency foundation completed

The original clean campaign [47726225013](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/actions/runs/47726225013), at `f32927e264e4940077d84cfdc23ae96e457d32c5`, completed its fresh Mathlib/support build and entered the project lanes. Its first inspected failures expose two execution defects. The affected stages remain unaccepted.

### Relative checkout path in the one-sided continuation

[Job 146380061280](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/actions/runs/47726225013/job/146380061280) received `--repo audited`. The audit driver resolves that checkout and runs commands with it as the working directory, but the source-fetch command used the unresolved `args.repo` in its script path. Python therefore attempted `audited/audited/verification/stable-discriminant23-frontier/fetch_landau.py` and exited 2.

The authenticated [failure summary](evidence/one-sided-fetch-failure-47726225013.json) records zero compiled project modules, `exactSourceCompilationReached: false`, empty build records and no acceptance receipt. The dependency archive download passed its digest check, but the lane's foundation-verification call comes after fetching and was not reached. No theorem verdict follows from this failure.

The correction changes only that script-path owner to the already resolved `audit.repo`; the manifest paths retain their intentional interpretation relative to the audited checkout. A new regression invokes the actual CLI with `--repo audited`, executes all three harmless Python fetch fixtures and checks both relative manifests. It stops before foundation setup or Lean. The regression reproduces the exact duplicated-path failure against the original runner; all 15 Python controls pass with the one-line repair.

The exact same original runner blob is present in expanded campaign `9ac0f1ca9dd5bcb2bfedba1d2c821d3bcd7340ca`. Publishing this correction prepares a subsequent execution; it does not change either already-running campaign or its evidence identity.

### Registered source compilation reached its configured memory ceiling

The complete retained logs for shards 00–04 show 21 fatal invocations across ten distinct modules. Every observed fatal invocation used `-j1 -M3500` and ended with `lean::memory_exception` / exit 134. Their other messages were warnings, deprecations and successful builds. No type/proof rejection was observed in those inspected full logs.

The [00–02 postmortem](evidence/registered-memory-failures-00-02-47726225013.json) preserves exact module/source, job, artifact and raw-log identities. [Shard 03](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/actions/runs/47726225013/job/146380061676) and [shard 04](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/actions/runs/47726225013/job/146380061670) were independently checked against their full retained artifacts as well. These shards authenticated their fresh foundation and empty project builds, then stopped during source compilation before declaration auditing or replay.

The immutable proof-source lakefile supplies the 3,500 MB limits. The registered driver's later `-M12000` applies to aggregate compilation, auditing and replay, so it cannot repair the earlier Lake build. Expanded revision `9ac0f1c` retains the same source-build invocation and original configuration.

The next resource repair must preserve the original lakefile and `check_config` gate. A separately recorded, deterministically derived Lake configuration can change only resource flags; its hash, actual compiler arguments, observed runner memory and process concurrency must be retained with the next result. The pinned Lake `--file` interface permits a separate configuration while `--dir` keeps the original checkout root. The current Lake environment uses `LEAN_NUM_THREADS=2`; reducing that pool is separate from each compiler's `-j1`, and a hosted pilot must measure the actual simultaneous compiler count. This resource policy is a next task, not an implemented or accepted repair in this change.

Both full campaigns retain their original revisions, completed work and failure evidence. The independent remaining lanes continue to produce their actual outcomes; a failed required stage prevents whole-campaign acceptance.

