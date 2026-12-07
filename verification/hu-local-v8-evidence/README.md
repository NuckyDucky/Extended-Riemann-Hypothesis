# Local Hu compatibility v8 — external evidence record

This is a **source-bound evidence index**, transcribed from and cross-checked
against the uploaded local archive
`ERH-Hu-Compatible-v8-20261207-152724.7z` (December 7, 2026).

- Exact original 7z SHA-256: `bd7ad33b966d5b14df6dd7d401fe5db6be5dffd995c12b929925dca8256341f9`.
- 330,069 archive bytes; 26 entries, of which 20 are files and 6 are directories.
- 14,863,196 uncompressed bytes.
- Original proof-source commit `388230f992d2b49255e26b648716bc497be9a781`.
- Control commit `f95974c4dfb421df942351ee5bd62565d3064edc`.
- Checked compatibility source commit `f54270c85a284b3cb81c5e6cc9f8083b976b32f4`.
- Local receipt schema `erh-windows-hu-compatible-local-v8`, `localCompatibilityChecksPassed=true`.
- **Not an accepted original-native Hu issuer and not an unconditional ERH proof.** The original root's direct definitional comparison is still a completed mismatch.

## What the archive establishes

The local audit reports all six theorem records (four derivative compatibility
lemmas, `nativeHecke`, and `HeckeSevenEighths.heckeL_zeroFree`). The final
two types have a completed exact match to the unchanged
`HeckeSevenEighths.heckeL_zeroFreeStatement`; the auditor reports only
`propext`, `Classical.choice`, and `Quot.sound`.

Local logs include the independent-replay completion markers for the
compatibility adapter and canonical entry. The candidate replay marker was
**carried from the preceding v7 execution after matching object hashes**.
The original challenge replay was also preserved from the earlier run.
The original 2,035,415,096-byte `HuTransportedCandidate.olean` was **not
included in this 7z**. It remains a separately authenticated dependency.

The included `HuDifferentiabilityCompatibility.olean` and
`HeckeSevenEighthsSolution.olean` hashes equal those in the already
accepted hosted compatibility-provider artifact. The archive contains the
local `audit/theorems.json`, `audit/original-root-types.json`, sources,
logs, receipts and small checked objects. See `checksums.json` for their
byte-exact digests and evidence scope.

## Existing hosted proof input

- [Accepted Hu compatibility provider, run 47696856318](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/actions/runs/47696856318)
- Hosted provider artifact `16007434213`, accepted receipt schema `hu-compatible-provider-v1`.
- Candidate artifact `15995084375`, with a retained outer copy `16004797063`.
- Four required exact object owners: `HeckeStableChallenge`,
  `HuTransportedCandidate`, `HuDifferentiabilityCompatibility`,
  `HeckeSevenEighthsSolution`.
- The large candidate is external even to the hosted provider ZIP, and must be
  reconstructed from its independently authenticated artifact for downstream
  use.

**Preservation note:** This directory records the archive's
hashes and mathematical verification boundaries. At the initial publication,
the binary 7z itself was **not** included in GitHub. The separate archive upload
is complete only when `ERH-Hu-Compatible-v8-20261207-152724.7z` exists in
this directory and `checksums.json:artifact.uploadedToGitHub=true`; the
dedicated CI control verifies the binary bytes against the pinned SHA-256.
The small local proof records must not be used alone as a replacement for
the accepted hosted provider and candidate.

## Next integration

Dottie's existing `Audit.prepare_hu()` still invokes
`verification/hu-native/run-native-provider.sh` and requires the old
three-module `HuTransportedProof` receipt. The new proof consumer must
check the actual `hu-compatible-provider-v1` receipt, assemble and verify
all four objects, then perform Dottie's relevant type/axiom and replay gates.
This branch begins with a separate, read-only fail-closed preflight; it
does not silently change `prepare_hu` or mark the height-31 census accepted.
