# Rebuilding the historical finite-grid proof from source

This check targets `FieldTarget.FiniteGrid.supplied_erh` on Lean 4.37.0 with the branch's pinned Mathlib. **The proof uses the OpenAI tensor argument.** It belongs to the historical comparison. Keep its sources, objects and search paths separate from the [independent cylinder work](../../liu-cylinder/research/prime-lists/README.md).

## What was checked

The local source port compiled the 2,414 modules in [this import order](sources.tsv). A separate [replay](ReplayRoot.lean) loaded 11,701 upstream modules and submitted 70,814 declarations from the project and its historical dependencies for kernel checking. The inventory contains 30,215 public theorem entries. The count includes the 798 OpenAI modules among the 2,414 source modules. No OpenAI proof module was preloaded as an upstream library.

[Statement437.lean](Statement437.lean) applies the resulting theorem to the explicit statement. For every number field $F$ it supplies an entire function $Z$ with

$$
 Z(s)=(s-1)\zeta_F(s)\quad(\Re s>1),\qquad
 (0<\Re s\ \land\ Z(s)=0)\ \Longrightarrow\ \Re s=\tfrac12.
$$

I checked the formal target source against the file in this checkout. This verifies the current Mathlib interpretation of the displayed statement. It does not establish a bitwise identity of all library definitions across compiler versions.

The [receipt](result.json) records the target, versions, source inventory digest, checker and axiom reports. Each of the three audited declarations uses only `propext`, `Classical.choice` and `Quot.sound`. An axiom list does not identify the method. Following the proof terms gives the following path.

`FieldTarget.FiniteGrid.supplied_erh`
→ `FieldTarget.FiniteGrid.supplied_line`
→ `FieldTarget.Recovery.matrix_obstruction`
→ `OAI.NumberTheory.Transcendence.Tensor.Diagonal.PhaseB._proof_1`.

The comparison in [CompareRoutes.lean](../../liu-cylinder/CompareRoutes.lean) also uses this obstruction. Nothing in this check supplies Liu's requested independent arithmetic estimate.

## Inputs

Use Python 3.11 or later. The manifest records the module, source location, patch set, original SHA-256 and final SHA-256 on each line. Local inputs use LF line endings. All 335 patched modules are checked before and after applying the edits. The closure follows the imports of `FiniteGridERH`. It omits unrelated portions of the broader source port.

| Input | Modules | Location |
| --- | ---: | --- |
| Current checkout | 1,466 | Relative paths in [sources.tsv](sources.tsv) |
| Historical archive | 895 | [standalone/sources.zip](../../../standalone/sources.zip), including 761 OpenAI modules |
| Additional OpenAI sources | 37 | [Historical checkout](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/tree/6584c1cadce594c7926352edd0c0600e93ffeaf4/vendor/openai-math/lean), directory containing `OAI` |
| Landau sources | 16 | [Pinned source](https://github.com/Deicyde/riemann-hypothesis/tree/ba2a065656ec7c638baa601994de3e0245ff6665/src), directory containing `Development` |

See the [external credits](../../../standalone/NOTICE.md) and [dependency ports](../../../stable-ports/vendor/README.md). The [local patch](lean437.patch) contains the changes for this target, including reduced imports and portions of modules needed for this proof. The [library patch](grh.patch) covers 33 prepared Lib inputs. The build reads existing dependencies. It does not fetch packages.

## Reproduction

Run from the repository root. Set `OAI` and `LANDAU` to the two input directories above. The source check requires no Lean process.

```sh
python -I -B -X utf8 verification/finite-grid-437/source/build.py --openai "$OAI" --landau "$LANDAU" --plan
```

A successful plan prints `Verified 2414 sources, 335 patched` and the inventory hash in the receipt. For a new independent compilation use the pinned compiler on `PATH` and an existing package root matching [the branch lock](../../../lake-manifest.json). Choose an unused output directory. On a shared machine, follow the local build queue and reuse verified files.

```sh
python -I -B -X utf8 verification/finite-grid-437/source/build.py --openai "$OAI" --landau "$LANDAU" --package-root "$PACKAGES" --out "$NEW_DIRECTORY"
```

The runner writes the sources and objects under `lib` and records logs and the receipt under `audit`. The local verification used shared workers and verified objects. I checked the public source loader against every source digest in that run, rechecked the object hashes, and used the recorded statement and replay logs to test the receipt parser. I have not repeated the full build with the serial command above. The [archive check](../README.md) remains available separately.
