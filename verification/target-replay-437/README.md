# A joint replay of 126 historical targets

The [target list](targets.txt) comes from 156 modules left over after the earlier grouped checks. Of these, 130 could be approached directly from source without the two generated proof objects. Lean 4.37.0 imported **126 targets together** and a second process replayed **90,689 declarations in 2,562 project modules**. Both processes loaded the same set of 14,263 modules including 11,701 upstream dependencies.

This is a historical compatibility check. It includes 716 OpenAI modules. Hypotheses in individual theorem statements still apply. For the separate arithmetic work, see the [cylinder dependency audit](../liu-cylinder/independence/README.md). This replay supplies no independent estimate for Liu's correlation constant.

## Scope

[Outside the replay](outside.tsv) records each omitted target and the prerequisite or prerequisites that separate it from this check.

| Targets | Prerequisites |
| ---: | --- |
| 4 | `ERH.StableCompactDirichlet` and its import chain, including the module itself |
| 6 | `AxiomDedekindTransportedCandidate` from the historical AxiomMath proof |
| 20 | Both `AxiomDedekindTransportedCandidate` and `HuTransportedCandidate` |

The four are `ERH.StableCompactDirichlet`, `CompactDirichletFieldLink`, `DirectAbelianScope` and `SpectralDirichletApplication`. A generated candidate must still pass its own statement and proof checks. These groups describe this particular snapshot. Counts from different checks can overlap.

## Source inputs

Use Python 3.11 or newer. The checker reads existing files offline. It never runs Lake. Pass the directories shown in the table, with each directory at the indicated revision.

| Source | Modules | Path |
| --- | ---: | --- |
| This repository | 1,780 | Paths relative to the checkout |
| Historical archive | 151 | [standalone/sources.zip](../../standalone/sources.zip) or `--archive` |
| [OpenAI math](https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean) | 580 | `--openai` points to `lean` |
| [Deicyde](https://github.com/Deicyde/riemann-hypothesis/tree/ba2a065656ec7c638baa601994de3e0245ff6665/src) | 50 | `--landau` points to `src` |
| [GRH formalization](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src) | 1 | `--grh` points to `grh-compact/src` |

The [inventory](sources.tsv) follows import order. Each of its 1,524 one-field rows uses the entire matching entry from the [finite-grid inventory](../finite-grid-437/source/sources.tsv). The remaining rows give the module, source, patch set, original SHA-256 and final SHA-256. Local text uses LF line endings. Of the 348 patched sources, 148 use [this patch](lean437.patch) and the others use existing patches. See the [external credits](../../standalone/NOTICE.md) and [vendor port notes](../../stable-ports/vendor/README.md).

## Reproduce the check

From the repository root, set `OAI`, `LANDAU` and `GRH` to those three source directories. This first command reconstructs every input, checks both hashes, checks the order and import closure and compares the expanded inventory and checker hashes with the [result](result.json).

```sh
python -I -B verification/target-replay-437/build.py --plan \
  --openai "$OAI" --landau "$LANDAU" --grh "$GRH"
```

For a fresh build, use the [pinned Lean compiler and prebuilt packages](../lean437/README.md). Put the Lean 4.37.0 executable on `PATH` and set `PACKAGES` to the root containing the existing `.lake/packages`. Choose a short, new output path with space for the project's private build. The checker refuses to reuse an output directory. On a shared Windows host pass `--gate` with the trusted local `gate19.py` path so each Lean job joins the queue.

```sh
python -I -B verification/target-replay-437/build.py --out /tmp/t437 \
  --package-root "$PACKAGES" --openai "$OAI" --landau "$LANDAU" --grh "$GRH"
```

The build imports all targets in one process. The [replay checker](../finite-grid-437/source/ReplayRoot.lean) validates object paths, rejects project axioms and direct uses of `sorryAx`, imports upstream dependencies, then replays the project declarations in Lean's kernel. It checks that no project module was preloaded. The local result used the existing verified 4.37 objects, with their source hashes, binary hashes and file identities checked before and after the replay.

## Repeated names

The [receipt](result.json) counts public theorem entries as they occur in the object files. There are 40,226 entries and 39,982 distinct public names. The aggregate replay stores one declaration per name. [CheckNames.lean](CheckNames.lean) compares all 244 repeated entries. Of those, 241 agree with their first declaration. Three have the same type and universe parameters with different proofs. These occur in generated equations for `MixedTate.Kalman.Win` and `Mobile.Collapse`.

A fresh build replays each of the four affected modules separately against its own imports. The checker rejects mismatched types and differences between declarations other than theorems. The result records which modules need this extra check.

The module and theorem name digests use sorted UTF-8 names joined by LF with no final newline, retaining repeats. The expanded inventory includes a final LF. The audit directory contains the logs and name lists for comparison.
