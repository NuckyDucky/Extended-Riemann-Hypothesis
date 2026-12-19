# GRH compact library on Lean 4.37

This historical compatibility check covers **300 of 573** modules in the [vendored library](../../../vendor/grh-compact/README.md). The [43 roots](roots.txt) import all 300 selected modules using only the pinned upstream packages. The joint import passed. A separate kernel replay checked 17,754 declarations. The public theorem inventory contains 5,063 names.

## What the counts mean

Each module contributes once, including modules shared by several roots. The total counts imported source files. To count what the historical theorem actually uses, follow the proof dependencies of that theorem separately. This check neither runs that theorem nor supplies a hypothesis to the [independent arithmetic work](../../../verification/liu-cylinder/independence/README.md).

## Repeat the check

Use the existing Lean 4.37.0 installation and the Mathlib revision specified in the [setup notes](../../../verification/lean437/README.md). From the repository root, use a new output directory and point `PACKAGES` at the existing project with the pinned `.lake/packages`.

```sh
python -I -B stable-ports/vendor/check.py grh-compact --plan
python -I -B stable-ports/vendor/check.py grh-compact --package-root "$PACKAGES" --out grh-437
```

The first command verifies the inputs without compiling any module. The second writes sources and outputs under `grh-437`, compiles the import closure and checks all the roots together before replay.

## Source record

The originals come from [grh-lean at 72fead1](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/Lib). The [patch](lean437.patch) applies in memory. The [edit index](sha256.tsv) records the before and after hashes for 164 files. The [other index](unchanged.tsv) pins the remaining 136 unchanged files. Both use UTF-8 text with LF line endings. The checker rejects overlapping indices, unlisted imports and an incomplete group. The source [attribution](../../../vendor/grh-compact/ATTRIBUTION.md), [notice](../../../vendor/grh-compact/NOTICE) and [license](../../../vendor/grh-compact/LICENSE) remain alongside the originals.
