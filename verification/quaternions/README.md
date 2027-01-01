# Reproducing On HyperComplex Applications of Quaternions

[Manuscript](../../docs/preprints/2027-01-01-quaternions/Quaternions.pdf) · [Section guide](Coverage.md) · [Formalization](proofs/PaperComplete.lean) · [Actions workflow](../../.github/workflows/quaternion-paper.yml) · [Run history](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/actions/workflows/quaternion-paper.yml)

## Quick checks

Run from the root of a full checkout with Python 3.11 or later. These commands use only the standard library.

~~~sh
python3 -I -B verification/quaternions/CheckPaper.py
python3 -I -B verification/quaternions/Graph.py
~~~

The first command checks the source archive and evidence and repeats the lattice and polynomial calculations. The second reads the recorded, zlib-compressed direct graph, checks the hashes, traverses the dependency edges, recomputes the reachability counts and verifies the classification of the cycles. The twelve imported results absent from the module's own dependency closure have separate audit records in Closure.json. The graph check inspects those records separately.

## Clean build

The GitHub workflow starts two jobs on separate Ubuntu runners. One runs the quick checks and compiles the actual submission ZIP twice with pdfLaTeX. The other checks the source inventory, builds all 1,558 non-package modules in a fresh directory with Lean 4.37.0, runs the census and the 231 axiom queries, then invokes the Lean kernel replay. The source plan includes 77 OAI modules. It excludes OAI tensor and price modules. The repository's locked Mathlib dependencies use the standard upstream package cache. No previous project objects or Windows library paths are used.

To reproduce the source plan locally, set OPENAI and LANDAU to the Lean source directories specified below. The two inputs and their revisions are also fixed in the workflow.

* [openai/math](https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean), directory lean
* [Deicyde/riemann-hypothesis](https://github.com/Deicyde/riemann-hypothesis/tree/ba2a065656ec7c638baa601994de3e0245ff6665/src), directory src

~~~sh
python3 -I -B verification/quaternions/Verify.py --plan --openai "$OPENAI" --landau "$LANDAU"
~~~

For the full check use the compiler and package root in the [Lean 4.37 guide](../lean437/README.md). Set PACKAGES to that prepared root and OUT to a path that does not exist. On a shared research machine use the existing queue, one worker and the checker’s --gate option. The following command is for a dedicated Linux runner.

~~~sh
ulimit -Sn "$(ulimit -Hn)"
ulimit -s 65536
python3 -I -B -u verification/quaternions/Verify.py --openai "$OPENAI" --landau "$LANDAU" --package-root "$PACKAGES" --out "$OUT" --workers 2
~~~

The [source ledger](Sources.tsv) names the module, build group, origin, port method, original SHA-256 and final SHA-256. Shared sources come from the existing port and its pinned patches. The other sources are taken directly from this checkout. Preserve their line endings. The replay code adapts the repository's [turn replay](../orb-turn-free/ReplayTurn.lean). The run artifact contains the build inventory, module logs, axiom names, module imports and replay graph.

## What the numbers mean

The manuscript reports the recorded Lean 4.37.0 verification. The exact [source hash and input pins](evidence/Pins.json), [first log](evidence/Local.txt), [second log](evidence/Replay.txt), [closure](evidence/Closure.json), [required dependency paths](evidence/RootPaths.json), [cycle classification](evidence/Cycles.json) and [project object digests](evidence/ImportHashes.json) are retained. Local directory prefixes have been removed from the published transcripts. The Lean source is unchanged.

The 194 explicit theorem declarations are distinct from generated declarations, definitions and imported results reported by the axiom commands. All 369 audited roots passed. The complete compiled module reached 125,851 declarations and 4,070,817 dependency edges. Only propext, Classical.choice and Quot.sound occurred. The recorded graph includes compiler-generated declarations. The clean replay separately checks safe declarations and walks the selected roots. Its counts can differ.

The executable Lean census and the two Python checks are computational evidence. The paper proves the implication in Corollary 9 under either of the stated estimates. The clean build does not prove those hypotheses.
