# Additional Lean 4.37 source modules

The [51 roots](scope.json) select **1,434 modules** for the Dedekind zeta, discriminant 23, and weighted theta proofs. The selection contains 244 additional modules, 160 other modules already available in the project and the 1,030 modules of the [class field theory port](../class-field-theory/README.md). The [owner map](paths.json) gives the checkout path for each additional module. It includes the project's existing stable copies where the Lean library configuration selects them.

The [Dedekind zeta vendor note](../../../vendor/dedekind-zeta-zero-free/README.md) identifies the AxiomMath sources at revision `09afbb4ce6570c1615d58509dc197fc9f0956b7d`. The original files and attribution remain in place. The [patch](lean437.patch) contains only the 19 changes needed by this selection. Its zero-context hunks use module paths. The [index](sha256.tsv) binds each module name to its original and resulting SHA-256 digests, using UTF-8 bytes with LF endings. The [closure](closure.json) also pins the final LF digest of every dependency outside the shared Lean and Mathlib packages.

## Local verification

The 51 roots imported together. Local verification used two kernel replays with the same pinned compiler and packages.

| Replay | Modules | Declarations | Public theorem entries | Distinct theorem names |
| --- | ---: | ---: | ---: | ---: |
| Original selection | 1,404 | 36,928 | 15,168 | 15,052 |
| [Extension](delta.txt) | 30 | 1,467 | 134 | 134 |
| Both inventories | 1,434 | 38,395 | 15,302 | 15,186 |

The declaration total sums the two replay counts. The second replay used the original selection as checked dependencies. Before the replay, all 1,404 original source digests and compiled object digests matched the first run. The extension added 28 owner modules and two dependencies, `MellinFixedTaylorTail` and `Gauss23CenteredHorner`. The public theorem inventories contain 15,186 distinct names across 15,302 entries. Lean can emit the same generated lemma name in several modules. These counts cover the import closure and do not measure dependencies of a single proof.

The local replays used hash-verified objects from the individual source checks, with LF rechecks for five files, and ran with `-j1 -M8500 --tstack=65536 -DmaxHeartbeats=3600000`. The clean-build command below uses the shared builder's settings. It checks the same LF source digests before compiling and replays the complete set in one invocation.

## Reproduce the checks

Run from the checkout root with Python 3.11 or later. The first command checks the 244 source files and their patches. The second resolves all dependencies with the repository's [Lean source planner](../../../verification/lean437/check.py), checks the exact source list and hashes, and prints those digests. These two commands require no Lean build.

```sh
python -I -B stable-ports/vendor/extra-owners/materialize.py .
python -I -B stable-ports/vendor/extra-owners/verify.py --plan
```

For a clean build, use the [pinned Lean 4.37.0 and Mathlib environment](../../../verification/lean437/README.md). Set `PACKAGES` to an existing workspace containing the compiled, pinned dependencies in `.lake/packages`. Choose a fresh output directory.

```sh
python -I -B stable-ports/vendor/extra-owners/verify.py --package-root "$PACKAGES" --out extra-437
```

The [runner](verify.py) calls [the shared builder](../check.py) with `-j2 -M10000 --tstack=65536 -DmaxHeartbeats=3600000`. Some finite arithmetic certificates supply their own local resource settings. The builder uses only the fresh output and pinned packages on `LEAN_PATH`. It imports all roots together and passes the complete local module list by file to [ReplayLiu](../../../verification/liu-cylinder/ReplayLiu.lean). Logs, module names, public theorem names, declaration count and hashes are under `extra-437/audit`.

## Proof scope

The replay rejects fresh axiom declarations and uses of `sorryAx`. It checks the declarations against the imported upstream environment. It excludes the OpenAI namespaces, and the runner also rejects historical `Lib` imports. The mathematical hypotheses in the theorem statements remain in force. For example, the solvable Galois descent result assumes the extension satisfies the Dedekind zeta Riemann hypothesis to derive the corresponding result for the base field. The finite-height sign and interval checks certify the particular ranges and margins in their statements. They do not establish an all-height zero bound.
