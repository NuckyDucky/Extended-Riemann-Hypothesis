# Rebuilding historical dependencies on Lean 4.37

These source ports support the [finite-grid comparison](../../verification/finite-grid-437/README.md) and the wider historical library. I keep the original files intact and apply edits in a separate output directory. The [cylinder checker](../../verification/lean437/README.md) runs independently and still excludes the OpenAI namespace.

| Group | Sources | Changed | Public theorems | Replayed declarations |
| --- | ---: | ---: | ---: | ---: |
| [Class field theory](class-field-theory/README.md) | 1,030 | 170 | 12,996 | 29,166 |
| [Additional local definitions](class-field-theory/local.txt) | 3 | 0 | 2 | 12 |
| [OpenAI math](openai-math/README.md) | 798 | 53 | 12,605 | 29,910 |
| [GRH compact library](grh-compact/README.md) | 300 | 164 | 5,063 | 17,754 |

These counts are from local source compilation, joint root imports and kernel replay on Lean 4.37.0. The first group contains all 1,028 class field theory modules in the historical import list, plus `RayClassSubgroupExistence` and `RayClassFieldReciprocity`. The three local definitions form a separate chain. The GRH compact row records the previous replay of 300 modules. The [expanded source check](grh-compact/README.md) covers 447 of the 573 archived modules with local per-file checks. Each row counts an import closure. The final proof term can use a smaller subset.

## Repeat the checks

Use Python 3.11 or later and the [pinned compiler and packages](../../verification/lean437/README.md). Run from the repository root. Set `PACKAGES` to the existing directory containing `.lake/packages` for this revision. The runner checks the pinned commits and reuses the package build without creating a new Lake workspace. Choose a fresh output path for each build.

```sh
python -I -B stable-ports/vendor/check.py grh-compact --package-root "$PACKAGES" --out grh-437
python -I -B stable-ports/vendor/check.py local-definitions --package-root "$PACKAGES" --out local-437
python -I -B stable-ports/vendor/check.py class-field-theory --package-root "$PACKAGES" --out class-437
python -I -B stable-ports/vendor/check.py openai-math --stage "$GRID/src" --package-root "$PACKAGES" --out oai-437
```

Prepare `GRID` using [the original sources](openai-math/README.md). For a short inspection, use `--plan` in place of `--out DIRECTORY`. That verifies the patch inputs and outputs, resolves the import order, and prints the SHA-256 of every source. It does not run Lean.

[The runner](check.py) uses only the fresh group and the shared upstream packages on `LEAN_PATH`. It compiles each source, imports the roots together, then replays the new declarations against their upstream dependencies. The module list is passed by file to stay within Windows environment limits. In the historical OpenAI group only, the explicitly read modules may have an `OAI` prefix. The preloaded environment may never contain `OAI` or `OpenAI`. The runner checks the resulting module inventory against the source set. It rejects new axiom declarations and uses of `sorryAx`.

The output directory contains the sources and objects in `lib` and the logs, input list, module inventory, public theorem names and final hash report in `audit`. The [original replay checker](../../verification/liu-cylinder/ReplayLiu.lean) remains unchanged.

The [archived kernel replay](../../verification/finite-grid-437/README.md) checks historical terms separately. The [source replay](../../verification/finite-grid-437/source/README.md) combines these dependencies with the remaining modules needed to check the finite-grid theorem against current Mathlib.
