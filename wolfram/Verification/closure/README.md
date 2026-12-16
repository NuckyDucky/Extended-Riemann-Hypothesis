# Independent Wolfram verification of the finite-grid theorem

**Accepted on December 15, 2026.** [Release.wls](Release.wls) checked the LeanLink translation of [`FieldTarget.FiniteGrid.supplied_erh`](../../../verification/cylinder-channels/comparison/axis/collision/radix/phase/grid/FiniteGridERH.lean) from an empty TypeTheory environment. The driver compared the type `ExtendedRiemannHypothesis.Statement` and the proof term with the [archived pair](../evidence/proof.wxf). No checkpoint was loaded.

| Measurement | Kernel record |
|---|---|
| Status | `TYPE_THEORY_ACCEPTED`, `IndependentTypeTheoryVerified = true` |
| Root theorem | Present, zero holes |
| Axioms reported by both environments | `Classical.choice`, `Quot.sound`, `propext` |
| Input order | 161,882 primary names in 33 batches of 4,800 and one of 3,482 |
| Output | 166,475 TypeTheory declarations, including generated entries |
| Inductive recursor groups checked | 2,179 |
| Elapsed kernel time | 3,941.4 seconds on the original machine |

**Evidence** · [Worker result](result.json) · [Supervisor result](latest.json) · [Kernel event log](console.log) · [Input and evidence hashes](manifest.json) · [Addition control](addition-control.json) · [Isolated label result](isolated-label.json)

## Reproduction result

A second native run on the same Windows PC used [replay.py](replay.py) with a new output directory, the same compiled project and checker DLL, and no saved prefix. It completed in **3,743.1 seconds**. The [second receipt](replay-result.json) and [second event log](replay-console.log) record the same verdict, input order, batch coverage, declarations, recursor counts, axiom list and hole count. Both runs used the exact [Release.wls](Release.wls) bytes in the manifest. The second run exercised the public launcher with existing compiled dependencies. A clean-room rebuild of all dependencies remains untested.

The [earlier conversion](../evidence/typetheory-status.json) hit an 8,000-call recursion limit at `Grammar.Params.label_slack`. The compiled checker passed that declaration in isolation and checked it again in the full run. The [Lean graph inventory](../evidence/graph-summary.json) counts 164,731 declarations in 5,491 modules. Primary inputs, graph nodes and generated kernel declarations count different objects.

## Audit the recorded evidence

Run from the repository root with Python 3.10 or later. These commands use only the standard library. The [Wolfram companion workflow](../../../.github/workflows/wolfram.yml) runs them on Linux alongside the finite Lean checks.

~~~sh
python -I -B wolfram/Verification/closure/audit.py
python -I -B wolfram/Verification/closure/test_closure.py
~~~

The audit verifies file digests, the archived root and provenance, all 34 batch boundaries, the kernel event sequence, both controls, and agreement between the worker and supervisor. The tests exercise altered results, incorrect keys, skipped batches and conflicting module files. These checks establish internal consistency of the published record. They cannot establish the proof by themselves. For an offline replay with Lean's own kernel, see [standalone verification](../../../standalone/README.md).

## Native replay on Windows

The following steps run the actual compiled checker. They use no cloud credits. Start from a short checkout path, for example `C:\src\erh`. Run PowerShell commands from the repository root unless a step says otherwise. Use trusted sources for compiled inputs.

### 1. Prepare the exact toolchain

- Use a licensed Wolfram Engine **15.0.0 for Microsoft Windows (64-bit), June 2, 2026**, with `wolframscript` on PATH, Python 3.10+, and Lean 4.35.0 available to Elan.
- Install Wolfram/LeanLink **1.2.15** and WolframInstitute/TypeTheory **0.92.1**. The driver uses private bridge functions from these versions. Use the matching releases or [install trusted local paclet archives](https://reference.wolfram.com/language/PacletTools/tutorial/CreatingPaclets.html) and check which versions resolve. Substitute the actual paths below.

~~~wolfram
PacletInstall["C:/paclets/LeanLink-1.2.15.paclet"]
PacletInstall["C:/paclets/TypeTheory-0.92.1.paclet"]
PacletObject["Wolfram/LeanLink"]["Version"]
PacletObject["WolframInstitute/TypeTheory"]["Version"]
~~~

- Build the native library with the TypeTheory paclet's own compiler and a supported Windows C compiler. The original [Compile.wls](Compile.wls) redirects output to a private library directory. Skip compilation if you already have that library and its matching JSON manifest. Use an empty directory for a new build.

~~~powershell
$check = "wolfram\Verification\closure"
$lib = "$check\Library\Windows-x86-64"
New-Item -ItemType Directory -Path $lib -ErrorAction Stop
wolframscript -file "$check\Compile.wls"
if ($LASTEXITCODE) { throw "Compilation failed" }
~~~

The compiler writes `TypeTheoryKernel-Wolfram-15.0.dll` and `TypeTheoryKernel-Wolfram-15.0.0.json`. Check the compiled program hash in [manifest.json](manifest.json). The original library build took about 18 minutes. The distribution of this repository excludes proprietary binaries.

### 2. Check the small example

~~~powershell
python -I -B "$check\replay.py" demo --library $lib --out "$check\runs\demo" --minutes 5
~~~

The control checks 26 primary names, produces 41 declarations with no axioms or holes, and tests the release of the Lean environment before all seven recursor comparisons. An invalid declaration using `Nat` as a proposition must be rejected with `PropositionExpected`.

The default launcher requires byte-identical recorded binaries. Independently compiled DLLs and Lean objects may differ. After reviewing the source of a trusted rebuild, add `--rebuilt` to each launcher command to allow differing binary hashes. The launcher reports and records the observed hashes. It still checks the compiler program hash, exact order signature, archive, theorem, controls and counts. Do not describe such a run as a byte-identical binary reproduction.

### 3. Supply a built Lean project

Use the [source revision from the original import](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/tree/02df1c622488d9d001e41480f4fab143df1f8ed7). Follow the [finite-grid source build](../../../verification/cylinder-channels/comparison/axis/collision/radix/phase/grid/README.md#verification-and-attribution) with the pinned suppliers, Mathlib and bundled `vendor/openai-math/lean`. The default Lake target and standalone proof export do not produce the required dependency libraries. A new source build requires the larger development environment described in that guide.

If the project already has `lean-toolchain` and all dependencies under `.lake\build\lib\lean`, set `$project` to its root. Otherwise use [stage.py](stage.py) to copy the compiled library roots into a **new** project. Replace the example paths with your grid build and supplier directories. Pass as many roots as needed. The copies preserve module paths, reject conflicting duplicates and leave the originals intact.

~~~powershell
$project = 'C:\erh-built'
python -I -B "$check\stage.py" --out $project C:\grid\lib C:\mathlib\.lake\build\lib\lean C:\suppliers\lib
~~~

The library root must contain `FiniteGridERH.olean` and `OAI\NumberTheory\Transcendence\Tensor\Diagonal\GrammarStep.olean` plus their transitive imports. Stage copies require substantial space. The reference library directory contains about 15 GB. To fingerprint an already staged tree without copying it, run `python -I -B "$check\stage.py" "$project\.lake\build\lib\lean"`. Extra unused modules also change the tree digest.

The library tree measured at publication contained 68,973 files, including 14,014 `.olean` files, totaling 15,167,210,158 bytes. Its `stage.py` SHA-256 was `eb71f3ed22fdf21300df285f140b527bfbb148e48011aac6fde90c8f2843c2e0`. This is a reference for comparing entire staged directories. Preflight checks the two pinned Lean objects and the checker DLL. The full run additionally checks the imported proof and dependency order.

### 4. Run from an empty environment

~~~powershell
python -I -B "$check\replay.py" preflight --library $lib --project $project
if ($LASTEXITCODE) { throw "Input check failed" }
python -I -B "$check\replay.py" full --library $lib --project $project --out "$check\runs\full"
if ($LASTEXITCODE) { throw "Inspect the new console.log and result.json" }
~~~

Each demo or full run requires a **new output directory**. The launcher writes the local plan, console log and kernel result there. The manifest's `identity` is a fixed input to the historical order hash, so a different local pathname need not change the order comparison. A new full run computes the actual order, type and term itself and compares the signature against the reference. No local slot A or B, private launch plan or prior environment is needed.

A successful run ends with `PASS  Fresh Wolfram full`. Check `result.json` for the verdict, no cached prefix, full coverage, zero holes and the allowed axioms. The printed numbers before completion are elapsed seconds, status, batch, completed primary names and whether the kernel is holding at a pause. Timing, process identifiers and local paths vary.

### Resources, controls and trust boundary

The reference PC had about 32 GiB of physical RAM and substantial Windows paging space. The 16 GiB Wolfram expression limit does not cover all native memory. Leave room for the Windows page file. The launcher stops its own process tree at 3 GiB available RAM, 8 GiB free disk or the wall-clock limit (160 minutes by default, configurable with `--minutes`). The optional Windows working-set trim checks the kernel image and direct parent before touching this worker. Use `--no-trim` to disable it.

Create an empty file named `PAUSE` in the output directory to hold the kernel at a batch boundary. Rename it to resume. The clock keeps running while paused. A process exit loses the in-memory proof state. The run deliberately avoids repeated full-environment serialization.

The last two batches are translated while Lean is still loaded. The driver obtains the expected Lean recursor types, releases the native environment, then checks the compiled declarations and compares the inferred recursor types by definitional equality. The recorded run completed 25 such comparisons after release. The earlier batches use LeanLink's recursor checks directly. The final inspection requires the root theorem, the exact allowed axiom set and no holes.

The result concerns the specified formal statement. The Lean import, translation, native compiler, TypeTheory implementation and treatment of built-in operations are part of the trust boundary. Readers can inspect the [theorem source](../../../verification/cylinder-channels/comparison/axis/collision/radix/phase/grid/FiniteGridERH.lean) to assess its mathematical interpretation.
