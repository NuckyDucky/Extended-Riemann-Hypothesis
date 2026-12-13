# Dottie seven-eighths supplier integration

This is a **proof-bearing continuation**, stacked on the read-only Hu consumer
preflight in PR #200. The original `Audit.prepare_hu` and the archived
`HuTransportedProof` issuer remain unchanged. The new
`run_supplier.py` driver subclasses that audit and replaces only the
provider hook for this explicit four-module path.

## Original mathematical interface, unchanged

- `validation/dottie-score/dedekind-mixed-theta/HeckeSevenEighthsTransfer.lean`
  imports `HeckeSevenEighthsSolution`. Its proof uses
  `HeckeSevenEighths.heckeL_zeroFree K 1` (the trivial idèle character) and
  obtains `FieldTarget.mixedThetaContinuation_ne_zero_above_seven_eighths`,
  as well as the ray-class transfer.
- `DedekindSevenEighthsCoverage.lean` imports the transfer.
- Scoped `DedekindDiscriminant23SevenEighths.lean` imports the unchanged
  coverage theorem. It proves
  `FieldTarget.discriminant23_character_ne_zero_above_seven_eighths` by
  reducing a class-character zero to a same-point Dedekind zero.
- `DedekindDiscriminant23RightStripCount` and the full class-factor census
  require this nonvanishing theorem, together with reflection, to cover the
  open strip through height 31.

The existing proof statements and their imported mathematical data are **not
modified** by this branch.

## Input and acceptance boundary

The **accepted** Hu provider comes from successful run 47696856318, artifact
16007434213. `fetch_provider.py` authenticates the GitHub artifact ID,
run, job, branch, SHA, ZIP digest and exact 34-member inventory. The fixed
provider contains only the three small object families; its accepted
four-family manifest also lists the external 2,035,415,096-byte candidate.

The original candidate is restored by the unchanged
`verification/hu-declaration-probe/candidate_inputs.py`, pinned to run
47652015879, artifact 15995084375. Its source, seal, checkpoint,
entire candidate object and configuration must pass the original byte-exact
verifier. Neither ZIP alone implies a fresh Dottie proof.

The new runner:

1. Uses the separate proof checkout at
   `388230f992d2b49255e26b648716bc497be9a781` and pinned Lean/Mathlib.
2. Requires both completed source-bound receipts and checks every original
   object size/SHA-256. No module is renamed or replaced by an empty façade.
3. Stages **all four** original object families under their exact names.
4. Independently kernel-replays every staged module against the actual import
   graph, then rechecks every staged object byte.
5. Audits `HeckeSevenEighths.heckeL_zeroFree` for its exact source-level
   type and transitive axiom boundary.
6. Compiles `HeckeSevenEighthsTransfer` from the original source, audits five
   transfer declarations, independently replays its object, then compiles,
   audits and independently replays the scoped `DedekindDiscriminant23SevenEighths`
   right-edge supplier.
7. Issues `supplier-accepted.json` only after all of these passes.
   This receipt is scoped to the Hu→Dottie right-edge supplier, not to
   complete finite-height Dottie acceptance.

The tool also supports `--mode full`, which delegates to the original
`Audit.run()` stage order with the new four-object provider hook. **That mode
is not launched by the new supplier workflow**. A full Dottie acceptance
still requires the finite class-factor count, height-31 weighted
certificates, all type/axiom gates and independent module replays.

## Execution

The isolated `dottie-hu-four-module-supplier.yml` workflow runs
Python/source guards first, then the pinned-archive and Lean verification
job. It preserves source hashes, replay logs and any failure text. It does
not upload the enormous candidate object as a new GitHub artifact.

To run locally with already authenticated input folders:

```bash
python3 changes/verification/dottie-hu-compatible/run_supplier.py \
  --repo audited --changes changes \
  --provider-dir /path/to/provider-inputs/provider \
  --provider-fetch /path/to/provider-inputs/fetch-receipt.json \
  --candidate-work /path/to/candidate-inputs/bundle \
  --candidate-receipt /path/to/candidate-inputs/download-receipt.json \
  --objects /path/to/empty-objects --evidence /path/to/empty-evidence \
  --mode supplier
```

**Scope:** Passing Python smoke tests or artifact preflight is not Lean
acceptance. The separate `HuProvider`, `HuDottieTransfer` and
`DottieRightEdge` stage receipts identify exactly which fresh operations
passed. The old direct-definitional mismatch remains a recorded fact.
