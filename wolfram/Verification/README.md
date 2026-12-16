# Verification records

The [standalone verification guide](../../standalone/README.md) describes the repository's Lean replay. The Wolfram companion has four distinct checks.

| Check | Evidence and scope |
|---|---|
| Finite arithmetic | [198 generated Lean statements](FiniteCertificatesGenerated.lean) cover 144 Gram entries, 45 inverse-row moments and nine dyadic inequalities. [Exact.wls](../Tests/Exact.wls) regenerates them in Wolfram. [check.py](../Tests/check.py) asks stock Lean 4.35.0 to check each statement and print its axioms. Each list must be empty. |
| LeanLink | [Import record](evidence/result.json), [module receipt](evidence/lean-verify.txt) and [log](evidence/wolfram-public.log) report a check of 12 declarations in the root module. The [394-byte WXF](evidence/proof.wxf) holds the root expression. Dependencies are external. |
| Graph traversal | [Summary](evidence/graph-summary.json) records 164,731 declarations in 5,491 modules, 5,924,788 reference edges and 4,876,497 theorem-body edges. Traversing the checked environment inventories dependencies. |
| Independent TypeTheory | [Accepted full check](closure/README.md) of the translated theorem. The [worker result](closure/result.json) records all 161,882 primary names, 166,475 final declarations and zero holes. The earlier LeanLink receipt's `NOT_REQUESTED` field applies only to that import. |

The [provenance record](evidence/provenance-public.json) pins the LeanLink inputs to [02df1c62](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/tree/02df1c622488d9d001e41480f4fab143df1f8ed7). The mathematical target is [FieldTarget.FiniteGrid.supplied_erh](../../verification/cylinder-channels/comparison/axis/collision/radix/phase/grid/FiniteGridERH.lean) of type `ExtendedRiemannHypothesis.Statement`. The source credits for Lean, Mathlib and the OpenAI results are in the [repository notice](../../standalone/NOTICE.md).

## Independent conversion result

On December 15, 2026, [Release.wls](closure/Release.wls) completed the independent check with the compiled Windows kernel. The [reproduction guide](closure/README.md) covers the exact inputs, controls, portable evidence audit and a new full pass. The final environment has exactly `Classical.choice`, `propext` and `Quot.sound` as axioms.

### Earlier recursion limit

The [earlier run](evidence/typetheory-status.json) passed the smoke test and matched the archived theorem expression. The conversion stopped after 50,012.6 seconds at [`Grammar.Params.label_slack`](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/blob/02df1c622488d9d001e41480f4fab143df1f8ed7/vendor/openai-math/lean/OAI/NumberTheory/Transcendence/Tensor/Diagonal/GrammarStep.lean#L650-L663) with `RecursionLimit` at 8,000 calls. The driver returned `NOT_ACCEPTED`. The [isolated compiled check](closure/isolated-label.json) subsequently accepted the same theorem. The successful full pass checked it again in dependency order.

A separate review of a repaired finite source passed 198 declarations under the three-axiom allowlist. Its nine stage proofs used `norm_num`. The checked-in finite source uses `decide` and CI requires an empty axiom list for every declaration. These checks cover finite arithmetic only.

## Graph inspection and historical experiments

These require a **built** Lean 4.35.0 project that can import `FiniteGridERH` and its dependency modules. The standalone proof export alone does not provide the compiled project. All commands below assume the working directory is `wolfram/`.

- To inspect the dependency graph, run [Trace.lean](Trace.lean) in the built project's Lean environment with a fresh output directory as the working directory. It writes `grid-graph.ndjson`. Run `python3 Verification/graph.py /path/to/grid-graph.ndjson results/graph` to check the inventory and reproduce the summary. To inspect a neighborhood, load [GraphExplorer.wl](../Kernel/GraphExplorer.wl), call `erhReadGraph` on that NDJSON file and pass the result and target name to `erhNeighborhood`. The raw graph and large derived files stay local.
- The earlier single-call experiment, retained to document the recursion limit, uses Wolfram 15, [LeanLink](https://resources.wolframcloud.com/PacletRepository/resources/Wolfram/LeanLink/ref/LeanToTypeTheory.html) 1.2.15 and WolframInstitute/TypeTheory (tested smoke version 0.92.1). With those already installed, create an ignored `plan.local.json` with absolute paths to the compiled project, the checked-in archive and a **new empty** output directory.

~~~json
{
  "project": "/path/to/built-project",
  "archive": "/path/to/wolfram/Verification/evidence/proof.wxf",
  "output": "/path/to/fresh-output"
}
~~~

Run `wolframscript -file Verification/TypeTheory.wls plan.local.json` only to start a new independent experiment. This can take many hours. The 16 GiB Wolfram allocation limit does not cap all process memory. Never reuse an active run's output directory.

The driver checks the smoke theorem, root identity, type, proof expression and axiom list before the full conversion. Acceptance requires a checked environment, the actual target theorem entry, and exactly `Classical.choice`, `Quot.sound` and `propext`. A smoke pass, a graph match, ongoing CPU use or an interrupted run cannot establish independent acceptance.
