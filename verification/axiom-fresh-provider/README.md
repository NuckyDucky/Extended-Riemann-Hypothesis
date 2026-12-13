# Axiom provider rebuilt in the current campaign

This lane reconstructs the Axiom proof candidate from its original textual proof
export, independently replays the newly saved object, proves the existing
compatibility wrapper again, and compiles and replays both native entries. It
uses no candidate, wrapper, native entry, or package object from an earlier run.
The common foundation is the only compiled dependency input; its packages must
have been built from exact pinned source earlier in the same campaign. The
official pinned Lean distribution is the sole precompiled external input.

The lane is prepared for hosted execution. Passing the Python preflight or
rejection tests is not a mathematical result. Only a completed hosted provider
job can issue `fresh-provider-receipt.json` with `accepted: true`.

## Source and theorem identity

The proof input is the exact 4,154,021,888-byte textual kernel export authenticated
by the original ZIP hashes in `axiom-main-native/native_gate.py`. The preserved
ZIPs carry text and archival input authentication; their old successful receipts
do not replace any new replay. This lane does not regenerate that textual export
from the upstream project's original Lean sources. It rechecks its complete
bytes, extracts the original Axiom prefix, and runs the unchanged source
selection, relocation, kernel replay, and original root type/proof identity
checks again.

The source SHA256 is
`0b5d603685aa6785090d5cd192cc658f36910579b30da7d9bf787737059603ee`.
The Axiom prefix contains 3,688,178,481 bytes with SHA256
`15b23c58ead1b2a808c95d951f1284ec1a97ca8360d697a472fa17db2c637d79`.
All 113,343 selected declarations must be replayed and saved. Both original
Main and quantitative theorem identities remain required.

The public theorem remains the exact existing statement: every number field has
a Dedekind zeta continuation differentiable away from 1, agreeing with the zeta
function when the real part exceeds 1, and nonzero when the real part exceeds
31/32, excluding 1. No additional premise, `sorry`, axiom, declaration alias, or
changed theorem statement is introduced.

The original direct comparison with the stable native statement is recorded
truthfully. A completed mismatch is diagnostic evidence. A timeout or kernel
comparison error is not relabeled as a mismatch. A candidate alone is never a
provider. The existing compatibility proof must subsequently establish both
native wrappers, retain their respective original proof dependencies, and pass
the unchanged semantic and axiom audits.

## Two hosted phases

Both jobs use these checkouts:

* `changes`: the exact current campaign commit, with these new controls and the
  existing unchanged Axiom controls.
* `audited`: proof source commit
  `388230f992d2b49255e26b648716bc497be9a781` with its original configuration.
* `foundation`: the common campaign artifact containing
  `foundation-receipt.json` and `dependency-objects/`.

Set `EXPECTED_FOUNDATION_RECEIPT_SHA256` to the foundation job's
`receipt_sha256` output. The common `verify_fresh_environment` API authenticates
the run ID, attempt, workflow commit, source/configuration pins, and complete
dependency object inventory before returning the only allowed dependency search
path. Each Axiom job creates an empty output object directory. The runner also
checks that its executing Python source and the foundation API are the committed
files in `changes`. Lean execution is rejected outside GitHub Actions.

First obtain the original textual-source ZIPs with the existing authenticated
downloader:

```sh
python changes/verification/axiom-main-native/fetch_hygiene_inputs.py \
  "$RUNNER_TEMP/axiom-original-inputs"
```

Then produce the fresh candidate:

```sh
python changes/verification/axiom-fresh-provider/fresh.py candidate \
  --repo audited --changes changes \
  --fresh-environment foundation/foundation-receipt.json \
  --dependency-objects foundation/dependency-objects \
  --source-archive "$RUNNER_TEMP/axiom-original-inputs/hu-original-proof.zip" \
  --source-verdict "$RUNNER_TEMP/axiom-original-inputs/hu-stable-proof-receipts.zip" \
  --out "$RUNNER_TEMP/axiom-fresh-candidate"
```

The candidate phase freshly compiles and replays the stable challenge, streams
and replays the original source, independently replays the saved candidate, and
performs both exact interface comparisons and their three-axiom checks. Its
receipt has schema `erh-axiom-fresh-candidate-v1`, `candidateReady: true`,
`accepted: false`, and `providerIssued: false`. It emits `receipt_sha256` through
`GITHUB_OUTPUT`. Upload the entire output directory without adding files inside
it afterward: its inventory is exact.

In a dependent job, download that same-run candidate artifact and the same-run
foundation. Set `CANDIDATE_RECEIPT_SHA256` directly from the candidate job output:

```sh
python changes/verification/axiom-fresh-provider/fresh.py provider \
  --repo audited --changes changes \
  --fresh-environment foundation/foundation-receipt.json \
  --dependency-objects foundation/dependency-objects \
  --candidate axiom-fresh-candidate \
  --candidate-receipt-sha256 "$CANDIDATE_RECEIPT_SHA256" \
  --out "$RUNNER_TEMP/axiom-fresh-provider"
```

This freshly compiles the unchanged `AxiomDifferentiabilityCompatibility`
source, performs its six-theorem semantic audit and independent replay, compiles
and independently replays the two unchanged native entry sources, then performs
the original native audit and four-target/five-family provider audit. The complete
imported object inventory is captured and checked for stability. Both public
entries must have exactly `propext`, `Classical.choice`, and `Quot.sound` as their
transitive axioms. The original accepted-provider issuer is not modified or used
to issue the new receipt.

The result has schema `erh-axiom-fresh-provider-v1`. It includes all five object
families under `objects/`, the candidate receipt chain, fresh execution logs,
semantic audit reports, current campaign and foundation identities, and hashes
of every retained file. It also emits `receipt_sha256` through `GITHUB_OUTPUT`.

## Consumer verification

Other campaign jobs can import this Python driver and call:

```python
receipt = fresh.verify_fresh_provider_bundle(
    provider_directory,
    provider_job_receipt_sha256,
    verified_foundation,
    changes_checkout,
)
```

`verified_foundation` must be the actual return value of the common
`verify_fresh_environment` call. The receipt digest must come from the producing
job's output. This API verifies the same campaign and foundation, source guards,
entire evidence inventory, original candidate checkpoint, compatibility/native
audit semantics and execution logs, all five object families, and the current
foundation bytes used by every imported module. It checks object identity at the
consumer's current roots; the producer's absolute paths remain provenance only.
Stage only the verified five families from `provider_directory / "objects"`.

The exported modules are:

* `AxiomDedekindStableChallenge`
* `AxiomDedekindTransportedCandidate`
* `AxiomDifferentiabilityCompatibility`
* `DedekindZetaZeroFree.Nonvanishing.Mellin.Quantitative.DedekindZetaNonvanishing`
* `DedekindZetaZeroFree.Main`

This preserves the exact current two-theorem native entry interface. Those
entries do not additionally export `continuation_unique_off_one`. A downstream
source requiring that declaration must compile its real dependency source or
report the missing interface. A provider receipt alone does not claim any
downstream consumer or analytic theorem has passed.

## Bounds and retained failures

The source transport has a 180-minute process bound and independent candidate
replay a 120-minute bound. Other phases use smaller per-process bounds. A shared
300-minute job budget limits each process to the time remaining; it can be set
with `--budget-seconds`, up to 19,800 seconds (330 minutes). Use a separate
candidate and provider job with a 350-minute hosted timeout, leaving time for
artifact upload. The workflow must upload all output directories with
`always()`, including nonzero and timed-out attempts. Raw source transport,
comparison, compiler, replay and resource logs are retained. An exception resets
the status to unaccepted and quarantines any receipt written before the failure.

The original compressed textual source is removed from the successful candidate
output after replay because the authenticated input ZIPs already preserve its
exact bytes. Failed attempts retain their current source and diagnostics. No
diagnostic checkpoint is an input to this fresh campaign lane.

Pure-Python checks:

```sh
python changes/verification/axiom-fresh-provider/fresh.py check --changes changes
python -m unittest discover -s changes/verification/axiom-fresh-provider/tests -v
```

The rejection tests cover different campaign attempts/commits/foundations,
changed proof sources or object bytes, additional old objects, symlinks and unsafe
paths, duplicate JSON keys, missing fresh replay evidence, changed original text
identity, incomplete checkpoints, changed native statements, additional axioms,
and confusion between a completed mismatch and a failed comparison.
