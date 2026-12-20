# GRH compact library on Lean 4.37

The current source check covers **447 of 573** modules in the [vendored library](../../../vendor/grh-compact/README.md). The [36 roots](roots.txt) include all 447 through their imports. Each module compiled locally against Lean 4.37.0 and the pinned Mathlib. The source check reproduced all 447 hashes from the recorded originals and matched the local build records.

The [previous 300-module snapshot](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/tree/5cb7b9a8bb91a13e5e4c82fb4d6abfc275291cb8/stable-ports/vendor/grh-compact) passed a joint import and separate replay of 17,754 declarations with 5,063 public theorem names. Those replay counts apply only to that snapshot. The larger set requires a new joint import and replay.

## What the counts mean

Each module contributes once, including modules shared by several roots. The total counts imported source files. To count what the historical theorem actually uses, follow the proof dependencies of that theorem separately. This check neither runs that theorem nor supplies a hypothesis to the [independent arithmetic work](../../../verification/liu-cylinder/independence/README.md).

## Repeat the check

Use the existing Lean 4.37.0 installation and the Mathlib revision specified in the [setup notes](../../../verification/lean437/README.md). From the repository root, use a new output directory and point `PACKAGES` at the existing project with the pinned `.lake/packages`.

```sh
python -I -B stable-ports/vendor/check.py grh-compact --plan
python -I -B stable-ports/vendor/check.py grh-compact --package-root "$PACKAGES" --out grh-437
```

The first command verifies the inputs without compiling any module. The second writes sources and outputs under `grh-437`, compiles the import closure and checks all the roots together before replay.

The [isolated historical workflow](../../../.github/workflows/erh-historical-port-replay.yml) accepts the manual choice `grh-compact`. On a fresh runner it reads the same toolchain and manifest, builds the library and saves the joint import, replay log and source hashes in the `grh-compact-437` artifact. A successful run covers this library alone.

## Source record

The originals come from [grh-lean at 72fead1](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/Lib). The [patch](lean437.patch) applies in memory. The [edit index](sha256.tsv) records the before and after hashes for 252 files. The [other index](unchanged.tsv) pins the remaining 195 unchanged files. Both use UTF-8 text with LF line endings. The checker rejects overlapping indices, unlisted imports and an incomplete group. The source [attribution](../../../vendor/grh-compact/ATTRIBUTION.md), [notice](../../../vendor/grh-compact/NOTICE) and [license](../../../vendor/grh-compact/LICENSE) remain alongside the originals.
