# AxiomMath candidate continuation

This workflow resumes the expensive work retained by
[run 47628758082](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/actions/runs/47628758082).
It does not parse or transport the original proof stream again.

## What is already recorded

The original run replayed 113,343 relocated declarations in memory and verified the
transported root theorem types and proof expressions against their exact permitted
renamings of the originals. It then saved a separately named candidate. Both subsequent
native-statement diagnostic comparisons exhausted memory, and the candidate's separate
independent replay reached its 30-minute limit. No native provider was accepted.

An earlier run had obtained a completed negative definitional comparison. The later
memory errors do not resolve that mismatch. The retained diagnostic types identify
relocated `DifferentiableOn`/`DifferentiableWithinAt` definitions and different topology
instance expressions as the interface to inspect.

## Exact continuation input

| Input | Pin |
|---|---|
| Repository/run/attempt | `NuckyDucky/Extended-Riemann-Hypothesis` / `47628758082` / `1` |
| Source commit | `fcd88b3c6002cd59b7a299378faf1ec61576ee72` |
| Artifact | [`15982458325`](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/actions/runs/47628758082/artifacts/15982458325) |
| ZIP bytes | `609026025` |
| ZIP SHA-256 | `17acd0a699a52c48a853a51ead793fbe124ec3385b7f81c2a07b0f9966c69370` |
| Original sealed manifest SHA-256 | `0e12c2ab46d905c1c7444786d7b0ebcec7680f179a05179345e339d90dfb539e` |
| Candidate object SHA-256 | `5b5e42b2cc61e903a39c1ecc0a8e1d69bf1c51f03c96fa10192968688596021d` |
| Lean commit | `eb6cafb7290e8bd5f2937522d8d804f58f02bafc` — Lean 4.35.0 |
| Mathlib commit | `56a005855ea17e0b0958f73ec801ae140b0a1679` |

The downloader checks GitHub run/repository/branch/workflow identity and the exact
archive digest before bounded extraction. It verifies the sealed manifest, original
source-identity checkpoint, candidate object, compiler/configuration pins, and the
unchanged original verification sources. The original `hygiene_checkpoint.verify`
checks still run. Download authorization is stripped before following redirects.

## Independent jobs

1. **Driver smoke:** run the Python rejection tests and elaborate the small Lean
   interface driver before either job downloads the 609 MB candidate.
2. **Independent replay:** use the unchanged exact-object `ReplayOne.lean` checker,
   with a 120-minute bound and a 14,000 MB Lean allocation threshold.
3. **Interface diagnostics:** in parallel, inspect each of the two theorem roots in a
   separate fresh process. These processes import the candidate and native challenge;
   they explicitly load full private imports and do not retain the original
   export/parser/relocation structures. Each has a
   30-minute bound. Raw types and relevant differentiability definitions are saved
   before the exact three-axiom gate and exact native-statement comparison.
4. **Summary:** join only reports for the identical candidate and current run. Verify
   raw log hashes and markers against the reports. A failed interface job does not
   cancel the independent replay, and vice versa.

The comparison distinguishes a completed match, a completed mismatch, and a kernel
comparison error. External timeouts are recorded separately. No guarded Boolean is
used for this exact-interface verdict.

## Acceptance boundary

Every report in this directory's workflow has `accepted: false` and
`providerIssued: false`. An interface diagnostic alone does not assert that an
independent replay passed. If both jobs pass, the summary records
`continuationGatesPassed: true`, which is limited to the candidate replay, exact
native interfaces, and the unchanged three-axiom requirement.

Native provider object issuance/replay, the unchanged quantitative entry and upstream
`Main` checks, and the original `axiom_main_gate.py` provider receipt remain required.
This workflow neither changes those requirements nor writes their accepted receipt
paths. It does not change either theorem statement or any mathematical hypothesis.

The workflow uses a separate file/path trigger and concurrency group. Publishing this
continuation does not trigger another full original-stream transport. Diagnostic
artifacts request 30-day retention.

## Preparation checks

The 18 Python tests use explicitly synthetic fixtures. They check exact provenance,
archive path restrictions, missing/duplicate phases, candidate/run mismatches,
timeouts, negative/error comparisons, axiom/target/marker rejection, and raw-log
tampering. They also check that even combined success cannot issue a provider.
These are verification-tool tests, not Lean theorem results. No local Lean execution
was used to prepare this change; GitHub's early smoke and subsequent jobs provide
the execution results.
