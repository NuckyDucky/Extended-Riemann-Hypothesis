# Dottie consumer of the four-module Hu compatibility provider

This is the first isolated, **read-only** consumer preflight for the accepted
`hu-compatible-provider-v1` output. It is separate from the old three-module
`HuTransportedProof` recipe in
`verification/dottie-certificate-reinforcement/run_audit.py::Audit.prepare_hu`.

## Pinned input and checks

The known accepted provider is [run 47696856318](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/actions/runs/47696856318),
artifact `16007434213`, source commit `f54270c85a284b3cb81c5e6cc9f8083b976b32f4`.
The preflight pins the **exact** SHA-256 of its 44,125-byte
`provider-receipt.json` and 2,834-byte `object-manifest.json`.

`consumer_preflight.py` verifies the actual accepted-provider schema,
execution identity, source-bound native theorem, all six expected theorem axiom
reports, the compile/audit/replay completion gates and the four module families:

1. `HeckeStableChallenge`
2. `HuTransportedCandidate`
3. `HuDifferentiabilityCompatibility`
4. `HeckeSevenEighthsSolution`

Every available provider `.olean` and permitted `.olean.private` /
`.olean.server` sidecar must match its exact byte size and SHA-256.
Unknown objects, symlinks, altered candidate declarations and the old
`HuTransportedProof` alias fail closed. The missing candidate is **not**
substituted with an empty or renamed module.

The hosted provider artifact intentionally contains only the three small
families. The actual candidate is 2,035,415,096 bytes in separately authenticated
artifact `15995084375`; its retained outer copy is `16004797063`.
Without this candidate's verified bytes, preflight reports
`readyForFreshDottieKernelChecks=false`.

## Using the preflight

Extract only the hosted provider artifact to a temporary folder, preserving
`provider-receipt.json`, `object-manifest.json` and `objects/`.

```bash
python3 verification/dottie-hu-compatible/consumer_preflight.py \
  --receipt /path/to/provider-receipt.json \
  --manifest /path/to/object-manifest.json \
  --provider-objects /path/to/objects
```

To verify the separately authenticated candidate before starting fresh Dottie
kernel work, append `--candidate-olean /path/to/HuTransportedCandidate.olean`.

The result intentionally always includes
`dottieProviderAccepted=false` and `height31Accepted=false`.
This script is a **preflight only**: it does not download evidence, authenticate
GitHub metadata on its own, compile the Dottie consumer, perform a kernel replay,
or issue a Dottie proof receipt. Those remain explicit subsequent gates.

## Required next integration

Extend Dottie's provider-consumer source map **version-aware**, rather than
replacing `native_gate.py` or mutating historical receipts:

- Authenticate the complete candidate artifact and the existing hosted provider
  evidence against their pinned GitHub run, artifact, source and SHA-256 identities.
- Assemble and hash all four object families using their original public names
  and a pinned Lean 4.35.0 / Mathlib environment. Authenticate object paths,
  imports and owner declarations.
- Compile the actual Dottie Hu-consumer modules with
  `HeckeSevenEighthsSolution` as supplier and confirm the source-level
  `FieldTarget.discriminant23_character_ne_zero_above_seven_eighths` bridge.
- Run fresh exact type, transitive axiom and named independent kernel replays,
  and preserve all downstream count/certificate gates.
- Only then issue a separate Dottie acceptance receipt. No acceptance can be
  inherited from this preflight or the separate local v8 archive.

The source-bound local v8 evidence index is at
`verification/hu-local-v8-evidence/`. It is corroborative only; the accepted
hosted Hu provider is the actual upstream supplier.
