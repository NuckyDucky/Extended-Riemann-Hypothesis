# Fresh Hu verification in the full source rebuild

This lane rebuilds the complete Hu transport and its native compatibility
provider. The original authenticated textual proof export is the proof source.
Every selected declaration is kernel-replayed again. No previous Hu candidate,
compatibility adapter, native entry, or accepted provider object is downloaded
or imported.

Only the pinned official Lean release is reused. Mathlib and the supporting
packages must come from this workflow run's clean source-built foundation.
`verification/full-rebuild/environment.py::verify_fresh_environment` checks the
exact source configuration, revisions, complete object inventory, workflow SHA,
run ID, attempt, and producing job's receipt digest before Hu starts and after
it finishes.

## Two source roots

`--repo` is the separate audited checkout at
`388230f992d2b49255e26b648716bc497be9a781`. It supplies the unchanged project
configuration and exact dependency source repositories. The runner's own
repository is the current workflow checkout. It supplies the protected Hu
transport, unchanged native challenge and theorem, compatibility proofs,
auditors, and the new orchestration.

The unchanged historical sealer records the audited checkout's SHA. The new
receipt records both that source SHA and the current workflow SHA. It also
binds every protected source byte and all new command logs/resources. No
historical receipt or original validation source is edited.

## Candidate job

```bash
python3 control/verification/hu-fresh-provider/run_fresh.py candidate \
  --repo audited \
  --out "$RUNNER_TEMP/hu-fresh-candidate" \
  --foundation-receipt "$RUNNER_TEMP/foundation/foundation-receipt.json" \
  --dependency-objects "$RUNNER_TEMP/foundation/dependency-objects"
```

The workflow must set `EXPECTED_FOUNDATION_RECEIPT_SHA256` to the foundation
job's output. `GITHUB_REPOSITORY`, `GITHUB_RUN_ID`, `GITHUB_RUN_ATTEMPT`,
`GITHUB_SHA`, and `GH_TOKEN` must describe the current campaign.

The candidate job performs these fresh operations:

1. Authenticate all original control/source bytes, materialize the exact
   memory-lifetime repair, and rerun its small relocation fixture.
2. Recover the original textual proof export and its original provenance.
   The historic kernel receipt authenticates this input's identity; it does
   not replace any current kernel replay.
3. Compile and independently replay `HeckeStableChallenge` using the fresh
   foundation.
4. Run the full original helper interface checks, decode the full archive,
   select the complete dependency map, and run the original one-shot kernel
   replay under `-j1 -M13000`.
5. Require all original root type **and proof identity**, helper, coefficient,
   auxiliary, anchor, and constructor gates before the new candidate exists.
6. Preserve the actual completed native differentiability mismatch. An
   allocation failure, timeout, kernel error, incomplete comparison, or changed
   statement cannot be substituted for that observation.
7. Seal the newly created candidate, diagnose its exact statement in a fresh
   process, and independently replay the complete candidate at `-M12000`.

The unchanged reconstruction currently expects the original 255,014-declaration
archive, 139,353 selected originals, and 139,392 saved declarations. A different
scope stops the run for inspection.

Compiler metadata such as `.ilean` and `.olean.hash` is treated as
non-proof material. The Hu object-family validator still requires each exact
expected `.olean` and its permitted `.olean.private`/`.olean.server` members,
rejects foreign objects, unsafe file types, symlinks and unknown metadata, and
retains any permitted metadata bytes in the same-campaign payload hash manifest.
An orphan `HuTransportedProof.olean.hash` does not authorize or stand in for an
original native proof object. Unexpected entries are named in the failure
diagnostic rather than silently removed.

The candidate receipt is `hu-fresh-candidate-v1`. It retains `accepted=false`
and `providerIssued=false`; it is an authenticated same-campaign handoff. The
candidate process has a 330-minute total budget, leaving the workflow job time
to preserve diagnostics. The transport's individual ceiling is 180 minutes,
the fresh native inspection's is 20 minutes, and the independent candidate
replay's is 90 minutes. The global remaining budget caps each phase.

On success, upload only `hu-fresh-candidate/export/` as the candidate artifact.
That directory contains the new candidate/challenge objects, exact sources,
logs, original source provenance, and the complete payload manifest. It omits
the redundant decompressed 4.15 GB source export. The runner writes
`candidate_receipt_sha256` to `GITHUB_OUTPUT`. On failure, preserve the new
partial logs and diagnostics as unaccepted evidence; do not run the provider
job.

## Provider job

Restore the same campaign's foundation and candidate artifacts. GitHub artifact
selection must use the current run/attempt and exact artifact name. Pass the
candidate receipt digest from the successful producing job:

```bash
python3 control/verification/hu-fresh-provider/run_fresh.py provider \
  --repo audited \
  --out "$RUNNER_TEMP/hu-fresh-provider" \
  --candidate-bundle "$RUNNER_TEMP/hu-fresh-candidate-bundle" \
  --candidate-receipt-sha256 "$EXPECTED_CANDIDATE_RECEIPT_SHA256" \
  --foundation-receipt "$RUNNER_TEMP/foundation/foundation-receipt.json" \
  --dependency-objects "$RUNNER_TEMP/foundation/dependency-objects"
```

The provider revalidates every carried source, candidate, command, helper and
native mismatch gate before importing the newly produced candidate. It then
performs a new actual-iff preflight; compiles, audits and independently replays
the unchanged five-theorem compatibility module; and compiles, audits and
independently replays the unchanged canonical `HeckeSevenEighthsSolution` entry.
All processes use `-j1 -M12000 --tstack=65536`.

The preflight is bounded at 180 seconds. Adapter and entry compilation, audit,
and replay have respective 10-, 5-, and 15-minute ceilings. The provider's
overall process budget is 70 minutes.

Only a fully successful new chain issues `hu-fresh-provider-v1` with
`accepted=true`, `providerIssued=true`. Its four actual object families are:

- `HeckeStableChallenge`
- `HuTransportedCandidate`
- `HuDifferentiabilityCompatibility`
- `HeckeSevenEighthsSolution`

All emitted private/server sidecars are included and hashed. No candidate is
renamed into `HuTransportedProof`. The original issuer's recorded mismatch is
preserved; the new canonical entry obtains the exact native theorem through
the freshly checked equivalence proof.

The provider artifact stores the large fresh candidate object once, in
`objects/`. Its original evidence is retained under `fresh-candidate-evidence/`
with an explicit object relocation map. Verification recreates the exact old
evidence layout from those same freshly built bytes in a temporary directory
and runs the unchanged original manifest verifier. This is a storage choice;
it does not reuse an earlier campaign's object or skip a replay.

Downstream code calls
`verify_provider_bundle(repo, bundle, expected_receipt_sha256, foundation)`.
Here `foundation` is the result of the shared
`verify_fresh_environment` function. The API checks the producing job's receipt
digest, current run/attempt/workflow SHA, current source binding, both complete
payload manifests, all carried original candidate gates, the actual adapter
and native theorem audits, independent replay logs, and every object family.
It returns the validated `hu-fresh-provider-v1` receipt. The downstream build
can then prepend `bundle / "objects"` to its fresh import path and must keep
its own exact-type, axiom, and replay requirements.

The native statement, number-field and character quantifiers, pole/analyticity/
coefficient clauses and `Re(s) > 7/8` conclusion are unchanged. The old provider
is recorded only for comparison and provenance. No historical object digest
is used as a substitute for a fresh gate.

## Local verification boundary

`python3 -m unittest discover -s verification/hu-fresh-provider/tests -v`
checks rejection of prior runs, attempts, receipts, proof scopes, incomplete
replays, disguised memory errors, renamed object families, sidecar changes,
and malformed evidence. These Python fixtures do not establish any Lean
theorem. All Lean compilation and kernel replay run in the hosted campaign.
