# Accepted spectral application dependency audit

The actual imported-RH application positive control completed its own full
gates in [run 47690265431](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/actions/runs/47690265431),
[job 146211071551](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/actions/runs/47690265431/job/146211071551),
at source [faa1acd572d93b10c0a7b9883e394eb7ba0a2473](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/commit/faa1acd572d93b10c0a7b9883e394eb7ba0a2473).
The prerequisite smoke job was `146210903939`.

Both the overall source/replay/audit receipt and the declaration-audit receipt
have `accepted=true` and `actualApplicationPositiveControlChecked=true`.
The original independent 18-target core receipt, run `47627313172`, job
`146011749005`, remains a separate accepted scoped result.

## Exact scope

The new job authenticated and restored all 838 completed source modules, then
freshly replayed `SuperZeta.UnitSpectrum`, `SuperZeta.MellinRootPeeling` and
`SpectralDirichletApplication`. The full audit retained every imported private
proof body and traversed type/value, constructor and recursor edges.

All 19 target reports passed. The 18 core targets have no transitive paths to
the auditor's specified named RH/GRH boundary; each independently traversed
axiom set agrees with the cache and is exactly `propext`, `Classical.choice`,
and `Quot.sound`. This is a recorded declaration-dependency result, not a
universal semantic-independence claim or a new uniform-in-rank theorem.

The actual application target is
`AlpogeSuperZeta.spectral_contact_on_quarter_line`. Its exact retained type says
that for every `s : Complex`, given `0 < s.re`, `s.re < 1/2`, and
`SuperZeta.UnitSpectrum.continuation s = SuperZeta.Reference.entireCorrection 1 s`,
one has `s.re = 1/4`. The positive control verifies the named imported theorem
dependencies in its actual proof. The required paths are:

1. `AlpogeSuperZeta.spectral_contact_on_quarter_line` →
   `ERH.StableCompactDirichlet.zeros_on_line` (proof/value edge).
2. The same first edge, followed by
   `ERH.StableCompactDirichlet.zeros_on_line` → `LFunction_eq_zero_re`
   (proof/value edge).

Both paths were independently checked against the corresponding nodes in the
streamed full graph. The application has 207,829 reachable declarations.
This positive-control success is not a new RH proof or unconditional ERH.

## Full graph and exact artifact

| Item | Exact value |
| --- | --- |
| Source artifact ID | `16005440504` |
| Source artifact name | `spectral-memory-application-faa1acd572d93b10c0a7b9883e394eb7ba0a2473-1` |
| Artifact ZIP bytes | `48625396` |
| Artifact ZIP SHA-256 | `c3e71fd9f5d4d72984ec98f91a1e0f494b0575e4b89c38803aad927a231785c3` |
| Artifact expiry | `2027-01-05T19:21:49Z` |
| Full report member | `declaration-audit/dependency-report.json` |
| Full report bytes | `668090521` |
| Full report SHA-256 | `896ac792e26fb7b05c288ade4a105021a0353aed81451e0272096a527ebc290e` |
| Unique graph declarations | `208485` |
| Graph edges, retaining all recorded labels and duplicates | `12194974` |
| Imported module records, all `importAll=true` | `12250` |

The artifact ZIP hash was verified independently. The entire 668,090,521-byte
report was streamed through SHA-256 and parsed one graph node at a time;
all 208,485 names were unique. The graph was not loaded as one large JSON
object. The original full graph remains in the source artifact, with its
expiry and exact content identity recorded here.

The full graph contains 166,219 theorems, 36,573 definitions, 2,421 inductives,
2,641 constructors, 545 recursors, 79 opaque declarations, three axioms and
four quotient kernel primitives. Its 12,194,974 edges comprise 4,179,553 type
edges, 7,998,474 value edges, 2,641 constructor edges, 751 recursor-constructor
edges and 13,555 recursor-RHS edges.

## Retention and receipt chain

The files `accepted.json`, `dependency-build-accepted.json`,
`declaration-audit/accepted.json`, execution/context manifests, configuration
files, auditor sources, compiler logs and resource reports are exact original
artifact members. They were not normalized or rewritten. `verification.json`
records 20 verified hash links through the overall receipt, dependency receipt,
graph receipt, source bindings, execution logs, exact auditor object, and fresh
root replay logs. The receipt identities are:

| Receipt | SHA-256 |
| --- | --- |
| Overall `accepted.json` | `805c9fb20901fd05b1d5acdb109facc53d5cf0972304845485ce99d6db06b185` |
| Dependency build/replay receipt | `baa45bfca39ea435c4faf14eeeec74e4e9e855617694a82d099cc4c109640b3e` |
| Declaration-audit receipt | `a5def8de6487cebd21215ce24cfcc164aaecdefebe009f498440813d32f320d3` |
| Overall manifest | `59359dca4dc7fa7e82df4858a38ea39c810b553fb5d3ac483bb8f71d33fbad66` |
| Auditor executions | `6df6b88104cc56e60f9232ceb94dce954334390bc922f70d71fb769e73bf6c16` |
| Auditor execution log | `1c5f556062df7be9e0ed2e6826594ce77979c624fe3235835c37e57061982bca` |

`target-report-excerpt.json` is explicitly an excerpt, not an original receipt.
It retains every original top-level field except the large `graph` array:
all 19 complete target reports, exact printed types and raw type expressions,
nine definition records, seven boundary declaration records, all 12,250
imported-module records, and every original policy field. Its wrapper records
the exact source report identity and the original prefix byte hash.

`application-path-excerpt.json` retains the actual application declaration,
both required paths, and all direct edges of their three supporting graph
nodes. `github-artifact-metadata.json` also records the current smoke,
authenticated-input, and completed-dependency artifact identities and expiries.
`hashes.json` identifies every retained or derived file in this directory.

## Resource result

The repaired full auditor exited zero after `180.89626530200002` seconds at
`-j1 -M11000 --tstack=65536`. The enclosing Python runner's resource report
records wall time `3:11.04`, maximum resident set size `10900492` KiB, and exit
status zero. The raw phase log separately records private-import completion,
all graph/target stages and complete streaming output.

The earlier run `47645913062`, source
`c5bbff4f44405150c8f041d274a9f7a1b1caa79f`, failed with an interpreter memory
exception at the same Lean cap. Its failure phase was not observed. The new
result establishes successful completion at that cap; these records do not
establish a measured before/after RSS reduction.
