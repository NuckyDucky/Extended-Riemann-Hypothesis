# Checking the ERH project on Lean 4.37

## All research groups together

From the repository root, with Python 3.11 or later, run the following command to check the source graph. It works offline with the files in this repository.

```sh
python3 -I -B verification/combined-437/build.py --project --plan
```

For a fresh build use Lean 4.37.0 on your path and an existing package root matching [the nine pinned revisions](../../lake-manifest.json). Use a new output directory. The checker verifies the compiler and dependency commits before compiling the first proof.

```sh
python3 -I -B verification/combined-437/build.py --project --replay \
  --package-root "$ERH_LEAN437_ROOT" --out /path/to/new-output
```

On the shared workstation follow [the local queue instructions](../../AGENTS.md) and pass `--gate /path/to/gate19.py`. For the same test on GitHub, select `project-437` in the [manual workflow](../../.github/workflows/erh-historical-port-replay.yml).

**What this checks.** The [group registry](../lean437/check.py) supplies the requested roots, including [StableResults](../../StableResults.lean). A root imported by another root needs no separate import. The checker compares shared source hashes with the historical inventory, compiles each project file once, imports the outer roots together and checks every repeated declaration name. If two proofs have the same statement and different bodies, the checker replays both owners separately. A final process replays the combined declarations in Lean's kernel. The project selection rejects loaded modules named under `OAI` or `OpenAI`.

For a successful replay, `audit/result.json` records the compiler, Mathlib, root list, declaration counts and hashes. `audit/order.tsv` gives every module and source digest. `audit/loaded.txt` and `audit/modules.txt` let you compare the import and replay processes. The [independent cylinder review](../liu-cylinder/independence/README.md) records the precise hypotheses for the selected arithmetic claims.

To inspect just one part, use the [individual group checker](../lean437/README.md). To reconstruct the older proof with additional upstream sources, use a separate output directory and the historical selections below.

### Share a small source archive

Run this from a Git checkout to create a new ZIP file for a reader.

```sh
python3 -I -B verification/combined-437/share.py --out ERH-4.37.zip
```

The [packager](share.py) selects the research source paths, checks them against the current commit, and includes the compiler and package pins, the two verifiers, the cylinder statements, sixteen research notes with seven supporting scripts, attribution files and a checksum list. Links within the selection work offline. References to additional files in the notes point to the corresponding Git revision. The package keeps the historical hash tables for comparison. It omits compiled objects, installed libraries and the historical source archive. The `project-437` job unpacks the ZIP and checks it against the fresh replay before uploading it as `erh-lean-4.37-source`.

The reader can run both offline checks in the extracted directory.

```sh
python3 -I -B verification/combined-437/build.py --project --plan
python3 -I -B verification/liu-cylinder/independence/verify.py --plan
```

### Compare an existing report

Use the directory containing `result.json` from a trusted replay. Pass the same source selection and any source directories used in that run.

```sh
python3 -I -B verification/combined-437/build.py --project --audit /path/to/audit
```

The comparison checks the source hashes in import order, roots, compiler and Mathlib identifiers, module and theorem lists, repeated names, and import and replay log totals. It runs without a compiler. To verify the proof terms yourself, use the replay command above.

## Historical proofs

[The inventory](snapshot.json) combines **5,214 distinct modules** under Lean 4.37.0 and [Mathlib b19a33db](https://github.com/leanprover-community/mathlib4/tree/b19a33db3379b26e9dd8e640ee93c4f0548fca0a). The compiler commit is `8ace68f13a4e75a6379035dc8cb6366221ca8c1d`. The [root lockfile](../../lake-manifest.json) supplies all nine package revisions.

**What has been checked.** The source check reconstructs all 5,214 modules and follows the imports to 181 roots. The [fresh Dirichlet run](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/actions/runs/50575748625/job/156057636011) imported its 214 modules together and replayed 3,513 declarations. The [receipt](dirichlet.json) pins that selection, including 1,319 public theorem entries with 1,315 distinct names. A joint kernel replay of all 5,214 modules remains outstanding.

This historical comparison includes **1,369 OpenAI modules**, including tensor arguments. It keeps the hypotheses of each theorem. Use the [separate cylinder audit](../liu-cylinder/independence/README.md) for the independent work on Liu’s estimate. Keep the two build directories and search paths separate.

### Choose historical sources

Run [build.py](build.py) from the repository root with Python 3.11 or newer. The script works offline. It accepts existing source directories and never updates packages.

| Selection | Modules | Roots | Purpose |
| --- | ---: | ---: | --- |
| `--dirichlet` | 214 | 3 | Test the shared Gaussian choice with `DirichletMajorant`, `DirichletPath` and `DirichletSharp` |
| `--native` | 2,819 | 57 | Resolve the [342 modules](native.txt) checked in the local port against the shared dependencies |
| `--core` | 4,049 | 78 | Check the original combined inventory |
| `--extended` | 2,510 | 104 | Check the 1,165 additional sources with their dependencies |
| No selection | 5,214 | 181 | Resolve the union of all of the above |
| `--root NAME` | Varies | Varies | Follow one module and its imports. Repeat the option for several modules |

The shortest example needs just the two indicated source trees.

```sh
python -I -B verification/combined-437/build.py --dirichlet --plan \
  --landau /path/to/riemann-hypothesis/src --grh /path/to/grh-lean/grh-compact/src
```

For the full inventory, supply the five pinned checkouts. The checker reads [the historical source archive](../../standalone/sources.zip) in place. A sparse checkout can pass the same file via `--archive PATH`.

| Option | Source revision | Directory |
| --- | --- | --- |
| `--landau` | [Riemann hypothesis](https://github.com/leanprover-community/riemann-hypothesis/tree/ba2a065656ec7c638baa601994de3e0245ff6665/src) | `src`, containing `Development` and `Formalism` |
| `--grh` | [GRH](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src) | `grh-compact/src` |
| `--tau` | [Tau Ceti](https://github.com/TauCetiProject/TauCeti/tree/3a7022b946e558072786359e54371dfa1c963326) | Checkout root containing `TauCeti` |
| `--dedekind` | [AxiomMath DedekindZetaZeroFree](https://github.com/AxiomMath/DedekindZetaZeroFree/tree/09afbb4ce6570c1615d58509dc197fc9f0956b7d) | Checkout containing `DedekindZetaZeroFree` and `vendor/class-field-theory/Lean4` |
| `--openai` | [OpenAI math](https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean) | `lean`, containing `OAI` |

```sh
python -I -B verification/combined-437/build.py --plan \
  --landau /path/to/riemann-hypothesis/src --grh /path/to/grh-lean/grh-compact/src \
  --tau /path/to/TauCeti --openai /path/to/math/lean \
  --dedekind /path/to/DedekindZetaZeroFree
```

* `--plan` checks the selected sources and their imports without running Lean.
* Replace `--plan` with `--export NEW_DIRECTORY` to inspect exactly those sources, the import order and the root list.
* Replace `--plan` with `--out NEW_DIRECTORY --package-root EXISTING_PACKAGE_ROOT --replay` to compile, import all selected roots together, check duplicate declarations and replay the proof terms. Use the [pinned compiler and existing packages](../lean437/README.md). On a shared machine pass `--gate /path/to/gate19.py` for the existing local job queue. Each build writes only into its new output directory.
* The [manual GitHub workflow](../../.github/workflows/erh-historical-port-replay.yml) checks all source hashes. Choose `group=combined-437` for the three Dirichlet roots or `group=combined-all-437` for the whole inventory. Both save the import order, logs and replay results. The larger run can compile two independent modules at once on a dedicated runner. The local shared queue keeps one compiler per job.

## What the extension adds

[The additional list](extended.tsv) contains 582 class field theory modules, 531 Dedekind zeta modules, 45 on valued fields, three on Galois cohomology and four signed prime-pair modules. Of the 1,165 entries, 1,155 use the AxiomMath checkout and ten read files already in this repository. [The patch](extended.patch) adapts 121 sources. The checker verifies both the original and resulting bytes. It leaves the external checkout unchanged.

The four signed prime-pair modules together use 1,348 sources. To check this selection, add these options to the command above.

```sh
--root SignedPrimePairSupport --root SignedPrimePairEnergy \
--root SignedPrimePairSelection --root SignedPrimePairSmallShell
```

The core and the extension share 1,345 dependencies. Adding the extension uses one former core root as a dependency, so counting the union gives 181 roots. The inventory covers a portion of the original Dedekind proof. It excludes `DedekindZetaZeroFree.Main` and the generated transport candidates.

## Checking the original Dedekind proof

The [provider diagnostic](diagnose.py) follows imports from `DedekindZetaZeroFree.Main`, the original proof used for the $31/32$ input. It uses the same compiler and Mathlib. Its [source and import hashes](dedekind.json) cover **5,500 modules**. Exactly **2,338** already have a checked source in this inventory. The other **3,162** come unchanged from [the pinned AxiomMath checkout](https://github.com/AxiomMath/DedekindZetaZeroFree/tree/09afbb4ce6570c1615d58509dc197fc9f0956b7d). Those files are candidates for the port. They are outside the 5,214-module replay.

```sh
python3 -I -B verification/combined-437/diagnose.py --plan --dedekind /path/to/DedekindZetaZeroFree
```

The source check takes the checkout root containing `DedekindZetaZeroFree/` and `vendor/class-field-theory/Lean4/`. It needs no other external checkout. For a fresh compile on a shared machine replace `--plan` with `--out NEW_DIRECTORY --package-root EXISTING_PACKAGES --gate /path/to/gate19.py`. Use the manual workflow group `dedekind-437` to run this check on GitHub.

Read `audit/diagnosis.json` for the separate totals and the status of the final module. The workflow requires the entire shared subset to compile. An error in an original candidate blocks its consumers while independent checks continue. A timeout has its own status. After the time budget, unstarted checks with available dependencies are marked `waiting`. Each blocked item lists its direct blockers. The workflow saves the failures and `audit/progress.jsonl` even if the shared subset fails. A green diagnostic records a completed comparison. A full claim about the theorem requires a successful build of the root, an audit of its statement and axioms, and a separate kernel replay.

## How the sources fit together

The core uses the [finite-grid inventory](../finite-grid-437/source/sources.tsv), the [126-target inventory](../target-replay-437/sources.tsv), the [compact library](../../stable-ports/vendor/grh-compact/README.md) and [215 additional entries](sources.tsv). Overlapping entries must have the same final SHA-256. The extra entries use the same five columns as the earlier inventories. The [49 additional edits](lean437.patch) apply at exact line positions and every resulting source is hashed again. The inventory digest uses the selected rows sorted by module name, joined by LF with a final LF.

One name had two local versions. This inventory uses the `GaussianDirichletVerticalGrowth` already checked by the [126-target replay](../target-replay-437/README.md). Its import of `GaussianVaughanFilteredDirichlet` adds 157 dependencies to the original 2,662-module selection. The three Dirichlet files are the only consumers of the changed version in that selection. A hypothesis such as `DirichletLZerosOnLine` remains a hypothesis.

The [scoped discriminant-23 sources](../dottie-certificate-reinforcement/scoped-count31/) supply finite counts. They omit the three downstream global equivalences `discriminant23_dedekindRH_iff_character_above_six`, `discriminant23_dedekindRH_iff_character_above_eight` and `discriminant23_dedekindRH_iff_character_above_nineteen_halves`. The [archived originals](../../validation/dottie-score/dedekind-mixed-theta/) remain intact. Those equivalences receive no credit from this check.

The [finite-grid replay](../finite-grid-437/source/README.md) and the [126-target replay](../target-replay-437/README.md) cover their stated selections. The [remaining target list](../target-replay-437/outside.tsv) distinguishes the compact Dirichlet dependencies from the two generated proof objects. An inventory entry alone cannot promote a target to a completed replay. See the [external credits](../../standalone/NOTICE.md).
