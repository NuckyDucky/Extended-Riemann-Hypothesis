# One Lean 4.37 source inventory for the historical proofs

[The inventory](snapshot.json) combines **4,049 distinct modules** under Lean 4.37.0 and [Mathlib b19a33db](https://github.com/leanprover-community/mathlib4/tree/b19a33db3379b26e9dd8e640ee93c4f0548fca0a). The compiler commit is `8ace68f13a4e75a6379035dc8cb6366221ca8c1d`. The [root lockfile](../../lake-manifest.json) supplies all nine package revisions.

**What has been checked.** The source check verified every input hash, applied each port edit and followed the imports to 78 roots. Individual builds and the earlier replays below have their own evidence. A joint kernel replay of all 4,049 modules remains outstanding.

This historical comparison includes **1,369 OpenAI modules**, including tensor arguments. It keeps the hypotheses of each theorem. Use the [separate cylinder audit](../liu-cylinder/independence/README.md) for the independent work on Liu’s estimate. Keep the two build directories and search paths separate.

## Start with the part you need

Run [build.py](build.py) from the repository root with Python 3.11 or newer. The script works offline. It accepts existing source directories and never updates packages.

| Selection | Modules | Roots | Purpose |
| --- | ---: | ---: | --- |
| `--dirichlet` | 214 | 3 | Test the shared Gaussian choice with `DirichletMajorant`, `DirichletPath` and `DirichletSharp` |
| `--native` | 2,819 | 57 | Resolve the [342 modules](native.txt) checked in the local port against the shared dependencies |
| No selection | 4,049 | 78 | Resolve the entire combined historical inventory |
| `--root NAME` | Varies | Varies | Follow one module and its imports. Repeat the option for several modules |

The shortest example needs just the two indicated source trees.

```sh
python -I -B verification/combined-437/build.py --dirichlet --plan \
  --landau /path/to/riemann-hypothesis/src --grh /path/to/grh-lean/grh-compact/src
```

For the full inventory, supply the four pinned checkouts. The checker reads [the historical source archive](../../standalone/sources.zip) in place. A sparse checkout can pass the same file via `--archive PATH`.

| Option | Source revision | Directory |
| --- | --- | --- |
| `--landau` | [Riemann hypothesis](https://github.com/leanprover-community/riemann-hypothesis/tree/ba2a065656ec7c638baa601994de3e0245ff6665/src) | `src`, containing `Development` and `Formalism` |
| `--grh` | [GRH](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src) | `grh-compact/src` |
| `--tau` | [Tau Ceti](https://github.com/TauCetiProject/TauCeti/tree/3a7022b946e558072786359e54371dfa1c963326) | Checkout root containing `TauCeti` |
| `--openai` | [OpenAI math](https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean) | `lean`, containing `OAI` |

```sh
python -I -B verification/combined-437/build.py --plan \
  --landau /path/to/riemann-hypothesis/src --grh /path/to/grh-lean/grh-compact/src \
  --tau /path/to/TauCeti --openai /path/to/math/lean
```

* `--plan` checks the selected sources and their imports without running Lean.
* Replace `--plan` with `--export NEW_DIRECTORY` to inspect exactly those sources, the import order and the root list.
* Replace `--plan` with `--out NEW_DIRECTORY --package-root EXISTING_PACKAGE_ROOT --replay` to compile, import all selected roots together, check duplicate declarations and replay the proof terms. Use the [pinned compiler and existing packages](../lean437/README.md). On a shared machine pass `--gate /path/to/gate19.py` for the existing local job queue. Each build writes only into its new output directory.
* The [manual GitHub workflow](../../.github/workflows/erh-historical-port-replay.yml) accepts `group=combined-437`. It checks the entire source inventory and runs Lean on the three Dirichlet roots. Its audit contains the import order, logs and replay counts.

## How the sources fit together

The checker reads the [finite-grid inventory](../finite-grid-437/source/sources.tsv), the [126-target inventory](../target-replay-437/sources.tsv), the [compact library](../../stable-ports/vendor/grh-compact/README.md) and [215 additional entries](sources.tsv). Overlapping entries must have the same final SHA-256. The extra entries use the same five columns as the earlier inventories. The [49 additional edits](lean437.patch) apply at exact line positions and every resulting source is hashed again. The inventory digest uses the selected rows sorted by module name, joined by LF with a final LF.

One name had two local versions. This inventory uses the `GaussianDirichletVerticalGrowth` already checked by the [126-target replay](../target-replay-437/README.md). Its import of `GaussianVaughanFilteredDirichlet` adds 157 dependencies to the original 2,662-module selection. The three Dirichlet files are the only consumers of the changed version in that selection. A hypothesis such as `DirichletLZerosOnLine` remains a hypothesis.

The [scoped discriminant-23 sources](../dottie-certificate-reinforcement/scoped-count31/) supply finite counts. They omit the three downstream global equivalences `discriminant23_dedekindRH_iff_character_above_six`, `discriminant23_dedekindRH_iff_character_above_eight` and `discriminant23_dedekindRH_iff_character_above_nineteen_halves`. The [archived originals](../../validation/dottie-score/dedekind-mixed-theta/) remain intact. Those equivalences receive no credit from this check.

The [finite-grid replay](../finite-grid-437/source/README.md) and the [126-target replay](../target-replay-437/README.md) cover their stated selections. The [remaining target list](../target-replay-437/outside.tsv) distinguishes the compact Dirichlet dependencies from the two generated proof objects. An inventory entry alone cannot promote a target to a completed replay. See the [external credits](../../standalone/NOTICE.md).
