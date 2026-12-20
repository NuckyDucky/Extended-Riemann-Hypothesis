# Checking the Lean 4.37 port

This branch checks project proofs with Lean 4.37.0 and the [pinned Mathlib revision](https://github.com/leanprover-community/mathlib4/tree/b19a33db3379b26e9dd8e640ee93c4f0548fca0a). A passing group covers the exact source closure listed by `--plan`. It does not settle hypotheses in the statements. In particular, the equivalences for `FieldTarget.LiuPrime.Bound` leave an estimate to prove.

The [Liu and Dottie proof map](../liu-cylinder/research/README.md) lists the individual groups and their assumptions. The [opening proofs](../liu-cylinder/early/README.md) include the exact signed comparison and the early quaternion reconstruction. The exact row and moment computations run in parallel with group selection. Each group also imports all its roots together to detect declarations that conflict when combined. Routine runs use the standard Lean checker. The additional checkers remain opt-in.

The `quartic` group checks both the archived and current models together. [QuarterLineImports](QuarterLineImports.lean) exercises the original module names alongside the shared quarter-line implementations. The two models use common [Dirichlet characters](../../lean-ideal73/QuarticCharacterTotal.lean) and [Hamilton operations](../../lean-ideal73/QuarticHamilton.lean). The direct and Lucas primality certificates are both retained. The even-conductor Gauss proof reuses the existing odd-conductor step.

The `heat` group includes the cubic and Dedekind local data, height samples and disk checks. The `odd` group includes the odd-grid recovery proofs. The `windows` and `transforms` groups cover Gaussian windows, quaternion products, Mellin transforms and estimates. See the [scope files](scopes) for the exact roots.

The `corners`, `ordered` and `returns` groups cover the remaining corner probes, ordered-mass comparisons and Dottie return geometry. The `reuse` group handles the two-cutoff calculation. Its arithmetic check in the workflow uses both archived tables, with no moment collection or external package.

The `channels`, `dwork` and `quadrature` groups cover the cylinder comparisons, signed weights and integral calculations. The prime-pair spire imports the existing prime-cell Mellin proof and keeps the qualified axiom checks. The `targets` group checks the supplied conjecture statements and their definitions. A successful build validates the formulation only. The 4.37 copy of SharpMordellConjecture spells out the ring map for the quotient while preserving the original statement file.

See [area and prime pairs](../liu-cylinder/research/README.md#area-and-prime-pairs) for the `fieldarea`, `schwarz`, `multiplicity` and `centered` groups.

## Toolchain-specific sources

The root Lake configuration and the moments scope select the Lean 4.37
versions under [stable-ports/lean-ideal73](../../stable-ports/lean-ideal73)
and [stable-ports/lean-quartic-orders](../../stable-ports/lean-quartic-orders)
where the legacy proofs require different APIs or import paths.
The original ideal-count project retains Lean 4.33.1. The original
quartic-order replay uses the separate Lean 4.19 project under `lean/`.
Use `--plan` to inspect the source selected for each module.

## Routine checks

Run from the repository root with Python 3.11 or later, Git and the pinned Lean toolchain available. First look for an existing package root with the same pins. Share it across workers and worktrees. Use an empty output directory for each clean replay. The project outputs are separate from the package root.

```sh
python3 verification/lean437/check.py --help
python3 verification/lean437/check.py cylinder --plan
python3 verification/lean437/check.py cylinder --package-root "$ERH_LEAN437_ROOT" --out .lake/cylinder-1
python3 verification/lean437/check.py rotor --package-root "$ERH_LEAN437_ROOT" --out .lake/rotor-1
```

Set `ERH_LEAN437_ROOT` to the directory that contains the prepared `.lake/packages` tree. On the local ERH workstation see [the shared build instructions](../../AGENTS.md). On a new machine with no compatible store, choose a new absolute path outside the worktrees and add `--prepare` to the first build only. A direct import path shares the files without copying them. Any second name created by a hardlink must also be treated as immutable.

The runner resolves the Lake source owners and [standalone proof groups](scopes/). It checks the compiler hash and package revisions, builds into an empty directory and replays the declarations in Lean. It rejects placeholders, project axioms and loaded modules under `OAI` or `OpenAI`. The report lists paths, hashes, timings and dependencies. The logs include the loaded modules and public theorem names.

[GitHub Actions](../../.github/workflows/lean-437.yml) selects affected groups for normal pushes. A change to shared code or the toolchain reruns the groups that use it. A new group has its own job. Runtime overlap is cancelled only for a superseded ordinary job in the same group.

## Milestone audit

On a push that touches a watched file, include one tag such as `[audit core]` in the head commit message to request an audit of just that group. The manual workflow also accepts the group name as its `milestone` input when available. Ordinary pushes run without this additional audit. On Linux with bubblewrap and GNU time, the local equivalent is

```sh
python3 verification/lean437/check.py core --package-root .lake/port437 --out .lake/core-audit --paranoid
```

The audit exports the dependency closure of the public theorem roots. It requires sandboxed axiom approval and successful results from Lean default, Lean paranoid, lean4lean, nanoda, con-leche and con-ron. Look in the job artifact for `logs/paranoid.json`, `logs/export.json` and `logs/resources.txt`. The last file measures the checker invocation after export. The [first core run](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/actions/runs/49853094697/job/153617688987) is one measurement for that group.

## Source boundaries

The [joint replay of 126 historical targets](../target-replay-437/README.md) includes a source inventory, pinned port changes and the four independent replays for names with alternate proof bodies. Its [list of excluded targets](../target-replay-437/outside.tsv) distinguishes four entries waiting for the compact Dirichlet proof from 26 entries whose original imports led to generated proofs.

The [isolated Liu replay](../liu-cylinder/replay-437/README.md) covers **14 more complete entry files** by selecting the required declarations from 18 supporting files. All **140 of 156** covered entries loaded together and passed the declaration comparison. The kernel replays cover 126 and 14 separately. The remaining 16 entries comprise the four compact Dirichlet targets and twelve discriminant-23 targets. The historical imports are separate from the [independent cylinder checks](../liu-cylinder/independence/README.md).

* [DottieCoordinates](../../lean-ideal73/DottieCoordinates.lean) gives the factorial phase and the marked height a single set of declarations. The calibration uses the disk center without importing the entire quartic zero calculation.
* [LiuPhase](../liu-cylinder/LiuPhase.lean) proves the exponent identity with the project's Gaussian transform. [LiuDottieTurns](../liu-cylinder/LiuDottieTurns.lean) uses it for the full turn, half turn, shifted center and mesh estimate.
* [CylinderTwistPaint](../cylinder-painting-research/CylinderTwistPaint.lean) supplies the original quaternion identities to the rotor and to the historical field comparison. [LiuClassSum](../liu-cylinder/LiuClassSum.lean) groups Frobenius powers and records the equivalence of the two prime estimates.
* The project keeps the historical comparison sources and proof receipts for reference. They have a different dependency graph. The [original 4.35 checkout](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/tree/6584c1cadce594c7926352edd0c0600e93ffeaf4) contains the original source reconstruction, including the 1,009 external OpenAI modules omitted here. Its `supplied_erh` result is outside the 4.37 proof groups.

## Open attribution check

The mixed-theta arguments use the source subset from [AxiomMath at 09afbb4](https://github.com/AxiomMath/DedekindZetaZeroFree/tree/09afbb4ce6570c1615d58509dc197fc9f0956b7d). The [upstream dependency notes](https://github.com/AxiomMath/DedekindZetaZeroFree/blob/09afbb4ce6570c1615d58509dc197fc9f0956b7d/README.md#dependencies) credit adapted analytic number theory code from `openai/math`. The import audit checks module names. Whether any of the credited adaptations enter these specific proof terms remains open for a separate source review.
