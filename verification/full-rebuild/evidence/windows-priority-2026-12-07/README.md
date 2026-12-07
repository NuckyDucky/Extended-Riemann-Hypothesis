# Windows source-compilation evidence — December 7, 2026

This evidence preserves **exact original bytes** of the user's seven local Lean
compilation logs and the `status.json` produced by the local ERH Priority runner.

- Parent campaign: [PR #187](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/pull/187).
- Theorem-source commit: `388230f992d2b49255e26b648716bc497be9a781`.
- Lean: `4.35.0` (x86_64-w64-windows-gnu); Lake: `5.0.0-src+eb6cafb`.
- Local resource-only overlay: **18,000 MB**, Lean threads **2**, machine
  memory **32,549 MiB**.
- Start: `2026-12-06T23:07:28-06:00`. Finish:
  `2026-12-07T02:06:58-06:00`.
- **Seven targets passed, zero targets failed**. All recorded exit codes 0.
- Local logs include module import-convention warnings; the selected declarations'
  printed axiom inventories contain the standard `propext`,
  `Classical.choice`, and `Quot.sound` only.
- Original lakefile SHA-256:
  `d42a54f2b6c4682f1c81ef4f5056447c3fb1553cd70902c022ed4ad58fa98e7f`.
- Original lake-manifest SHA-256:
  `3cb1f8cd0b6af6bf1a5f7c9d11f5dd726eaf6cf2c23c5218db431f9f29037ac5`.
  Both were unchanged after the batch.

## Original files

These are the actual **PowerShell UTF-16LE logs** with BOM and CRLF line
endings, preserved byte-for-byte; GitHub may not render them inline.
Download raw files for the original output. SHA-256 in `status.json` applies
to these exact raw bytes, not a re-encoded text rendering.

| File | Compilation seconds | Original SHA-256 |
| --- | ---: | --- |
| [`001-_FieldTarget.log`](./001-_FieldTarget.log) | 10155.8 | `6e47d4f3aa08ac8dcc63123820b16ee379cd706abfa96e34d03ddd5a091aed96` |
| [`002-_DedekindRationalPrimeFibers.log`](./002-_DedekindRationalPrimeFibers.log) | 15.8 | `3ea8344ba7404ab6ce06dbcbe3d2379a332af0d047212bb77761bc772cfc370c` |
| [`003-_DedekindFiniteRamification.log`](./003-_DedekindFiniteRamification.log) | 175.7 | `691bf86653d4eb8b02f72527b3c7cbbb88a9ded3c814e322d176458dc8e9e21c` |
| [`004-_DedekindUnramifiedFrobenius.log`](./004-_DedekindUnramifiedFrobenius.log) | 17.3 | `746903b88714ccf7cf41e2f98742f4bb7317d749ecce0966d3b25c594f984c37` |
| [`005-_PrimeHornFlipData.log`](./005-_PrimeHornFlipData.log) | 358.6 | `cea84cc9e35733d01dbf460840a52d96f89f16405096f8a02385525d024afda6` |
| [`006-_PrimeWindowDenominator.log`](./006-_PrimeWindowDenominator.log) | 28.1 | `354f8b0666c2f3e9c1dbbdcb0283097a4475e82e21990537e261efa467f0b6c2` |
| [`007-_RationalPanelQuadrature.log`](./007-_RationalPanelQuadrature.log) | 18.7 | `03dc1a2a40a042ada71d4b15b3c528cbd962e14da64389b2963aa4b8875f0e16` |
| [`status.json`](./status.json) | — | `2b339149f562da0da6b0213b47f1d65936cac3e0d31ebfd18b7ed058e936fc05` |

Git blob SHAs were checked against `git hash-object` of each original
uploaded file before the commit was constructed.

## Verification boundary

This **resolves the seven selected local source-compilation targets** under the
specified larger memory budget. It does **not** certify all 1,927 registered
project roots, fix or replay Hu itself, establish ERH, or replace independent
Lean kernel replay / hosted axioms-and-declarations audit. The original status
also records `proofAcceptanceIssued: false` and
`originalCIKernelReplayPerformed: false`.

The original local compiled `.olean` cache has **not** been uploaded in this
evidence package. It remains in the source-build workspace on the Windows PC;
this record preserves the successful build results and their provenance.
