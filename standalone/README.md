# Check the ERH proof from one checkout

[The theorem][root] is `FieldTarget.FiniteGrid.supplied_erh : ExtendedRiemannHypothesis.Statement`. The [statement][statement] quantifies over every number field. It asks for an entire function agreeing with the pole-cleared Dedekind zeta function on $\Re(s)>1$ and requires every zero of that function in $\Re(s)>0$ to have real part $1/2$.

**Unconditional** refers to the absence of extra mathematical hypotheses in this theorem. **Self-contained verification** means that the repository includes the proof terms and definitions needed for the kernel to check it offline. The proof uses earlier mathematics, including the OpenAI results credited in the [argument guide][guide].

## Run the kernel

Use the official Lean 4.35.0 distribution and Python 3.10 or newer with its standard `lzma` module. If you use Elan, install the toolchain once with `elan toolchain install leanprover/lean4:v4.35.0`. For a direct installation, put the toolchain's `bin` directory on `PATH` or set `LEAN435_BIN` to that directory. Allow at least 2 GiB of temporary disk space for the expanded export. Kernel checking takes several minutes and can be silent during replay.

From the repository root, run

```sh
python -I -B standalone/verify.py
```

With the toolchain installed, you can disconnect from the network. The only repository files this command needs are [verify.py](verify.py) and the [proof directory](proof/). It uses no Lake build, project imports, cached objects or credentials. For an isolated copy, place the script beside `proof/` and run `python -I -B verify.py`.

A successful run ends with

```text
AXIOM Classical.choice
AXIOM Quot.sound
AXIOM propext
ROOT FieldTarget.FiniteGrid.supplied_erh TYPE ExtendedRiemannHypothesis.Statement
Running leanchecker --from-export in an empty directory...
Lean default kernel accepts the solution
STANDALONE_ERH_PASS FieldTarget.FiniteGrid.supplied_erh
```

The kernel prints the acceptance line. Python prints the last line only after the integrity, theorem and axiom checks pass, Lean exits successfully and its acceptance message is present. The [earlier trust-zero replay][replay] is a separate verification through the compiled modules.

## What Lean checks

The 19 XZ files contain consecutive byte ranges of one Lean 4.35 `leanexport` stream in format 3.1.0. The stream includes definitions and proof bodies for the reachable declarations, including the mathematical libraries. It is plain newline-delimited JSON after decompression. The [manifest](proof/manifest.json) records the part lengths and SHA-256 digests.

1. The verifier checks the compressed parts and reconstructed stream against pinned hashes. It checks the statement prefix, resolves the names in the export, inspects the last theorem's type and checks every axiom record against the three entries above. These checks are specific to the exact bytes of this release.
2. The checker shipped with Lean reads those terms into an empty environment and replays the declarations with the kernel. You can read `checkExport` in the toolchain at `src/lean/LeanChecker.lean`. The Python verifier clears project search paths and runs it in a new working directory.
3. A reader can independently check the meaning of the target by exporting [the statement][statement] with Mathlib alone. The complete statement-only export is the first 209,039,866 bytes of the proof stream. This comparison covers the definitions behind the statement as well as its name.

| Data | Bytes | SHA-256 |
| --- | ---: | --- |
| Statement prefix | 209,039,866 | `8d643a7bfc9a64c77bcb8975116aa6951ed9875921096fe5b7a6358b1dd70480` |
| Full export | 1,849,010,543 | `50c6ed126bb79b0f0f05eaf67e7b7f27493b4152a3eeaac06b148d723c702e17` |

To inspect the data and skip kernel replay, use `python -I -B standalone/verify.py --inspect-only --extract proof.ndjson` with a new filename. This prints `INSPECTION_ONLY`. To check without using Python at all, the following POSIX commands decompress the parts, print the full hash and run the stock kernel. Compare the digest with the table and check the theorem and axioms separately if you use this route.

```sh
xz -dc standalone/proof/part-*.xz > proof.ndjson
sha256sum proof.ndjson
"$(lean --print-prefix)/bin/leanchecker" --from-export proof.ndjson
```

## Compare the target independently

This optional comparison needs a separate, already-built Mathlib package directory matching the [pinned revisions](../lake-manifest.json). The [reference script](reference.py) checks the Git revisions, copies only the statement source into a temporary directory, compiles it and runs `leanexport FormalTargets.ExtendedRiemannHypothesis -- ExtendedRiemannHypothesis.Statement`. It excludes the GRH package and all project objects from the search path. Use a new output file.

```sh
python -B standalone/reference.py /path/to/.lake/packages statement.ndjson
python -I -B standalone/verify.py --reference statement.ndjson
```

Look for `REFERENCE_PASS`, `INDEPENDENT_STATEMENT_MATCH` and the kernel acceptance above. This is a byte comparison for the recorded Lean and package versions. Different serialization or compiler revisions can change the bytes.

## Read the sources

[Download the source companion](sources.zip) or search the [module index](modules.tsv). The archive gives one readable Lean file per module in the [recorded dependency trace][report]. For instance, open `src/FiniteGridERH.lean` for the final proof and `src/FormalTargets/ExtendedRiemannHypothesis.lean` for the target. The index lists how many of the 164,731 reachable declarations came from each module, the file origin and a SHA-256 hash after LF normalization.

| Index origin | Modules | How to find the file |
| --- | ---: | --- |
| `grid` | 942 | Use the path under the prepared `src/` directory. These include 761 OpenAI modules. |
| `repo` | 1,036 | Follow the path from the repository root. These include the earlier cylinder, Super Zeta, class-field and zeta modules. |
| `library` | 3,513 | Open the path under `src/` in the source archive for Lean, Mathlib, Batteries and Aesop. |

To check all 5,491 source entries and regenerate the 993 staged grid files offline, run

```sh
python -B -X utf8 standalone/sources.py --prepare grid-sources
```

Choose a fresh output directory or omit `--prepare grid-sources` for a temporary one. The command checks the [1,009 original OpenAI inputs](../vendor/openai-math/README.md), applies the pinned edits and selection, and compares each reachable grid source with the archive. The staging build includes 51 additional modules outside the final theorem's dependency trace. Success prints `SOURCE_INVENTORY_PASS`. This check validates the source inventory and saved records. Use the kernel command above for proof checking.

## Historical tactic build

The source companion is a reading archive of the modules that contribute proof terms. Re-elaborating the original tactic scripts also loads tactics, imports and prior compiled modules that leave no declarations in the final proof. The older build therefore still requires its compiled suppliers and Mathlib on `LEAN_PATH`. The default root `lake build` targets `StableResults`. Follow the [historical build instructions][build] for a fresh grid build, using the repository's `vendor/openai-math/lean` as the upstream path. There is no need to clone OpenAI's repository.

With that environment and `FiniteGridERH.olean` available, the original proof stream was produced by `leanexport FiniteGridERH -- FieldTarget.FiniteGrid.supplied_erh`. Capture standard output as bytes. We split it at 96 MiB boundaries and compressed each part independently using Python's `lzma.compress` with preset 5. The [license and attribution notes](NOTICE.md) identify the sources used in both packages.

[root]: ../verification/cylinder-channels/comparison/axis/collision/radix/phase/grid/FiniteGridERH.lean
[statement]: ../verification/formal-target-integration/FormalTargets/ExtendedRiemannHypothesis.lean
[guide]: ../verification/cylinder-channels/comparison/axis/collision/radix/phase/ARGUMENTS.md
[replay]: ../verification/cylinder-channels/comparison/axis/collision/radix/phase/grid/evidence/replay.log
[report]: ../verification/cylinder-channels/comparison/axis/collision/radix/phase/grid/evidence/report.json
[build]: ../verification/cylinder-channels/comparison/axis/collision/radix/phase/grid/README.md#verification-and-attribution
