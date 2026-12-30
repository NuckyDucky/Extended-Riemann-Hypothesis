# Prime Orb phase II · Integer tests and polygon expansions

[Read the nine-page Phase II working paper](../../docs/preprints/2026-12-29/PhaseII.pdf) · [Guide and source](../../docs/preprints/2026-12-29/README.md) · [Notebooks](Topics.md)

I can recover the exact price pair from a single recurring obstruction. I can also move the separator problem to the real span of certain **integer** arrays. The unresolved step is to exclude the crossed target from that span at a uniform height and an exponential list allowance, independently of the historical construction.

This is the research archive for the sequel to [the December 28 paper](../../docs/preprints/2026-12-28/PrimeOrb.pdf). I kept the earlier argument as a control. My reference price type is `@OrbArithmetic.price_pair`. This research concerns that type and the cylinder tests.

## Where to start

| Question | Source and scope |
|---|---|
| How little failure suffices? | [Cofinal failure](work/orb-phase2-29/PrimeOrbCofinal29.lean) fixes the three parameters before the good widths. [One phase](work/orb-phase2-29/schedules/alternate/OnePhase.md) recovers this input with the historical suppliers. |
| Which part can be separated from those suppliers? | [Flat and loose expansions](work/orb-phase2-29/PrimeOrbFlat29.lean), [price from a hard web](work/orb-phase2-29/PrimeOrbFlatten29.lean), [converse](work/orb-phase2-29/PrimeOrbEquivalent29.lean) and [closed control](work/orb-phase2-29/PrimeOrbWebControl29.lean). |
| What would a test failure imply? | [Integer sums](work/orb-phase2-29/IntegerSums.md), [walk](work/orb-phase2-29/PrimeOrbWalk29.lean) and [span equivalence](work/orb-phase2-29/PrimeOrbNear29.lean). The nonlinear criterion in the note is a written argument. |
| What can I separate directly? | [Two strips](work/orb-phase2-29/TwoFlags.md), [six uniform bounds](work/orb-phase2-29/simultaneous/unequal/Review.md), [small lists and determinants](work/orb-det-main29/README.md), [projected rank](work/orb-librarian-postmask29/PostMask.md). |
| What does one price proof actually depend on? | [Twelve roots](work/orb-librarian-web-audit29/WebTensor.tsv), [first entries](work/orb-librarian-web-audit29/FirstExits29.tsv), [all supplier paths](work/orb-librarian-web-audit29/SlotPaths29.tsv), [sixteen departures](work/orb-librarian-web-audit29/OldOnly16.tsv). |
| Where does geometry save a step? | [Fixed legs](work/orb-phase2-29/depth/fixedleg/FixedLeg.md), [broadcast](work/orb-phase2-29/depth/fixedleg/broadcast/Broadcast.md), [width moves](work/orb-phase2-29/PrimeOrbFlow29.lean) and [square remainder](work/orb-phase2-29/PrimeOrbFlowSquare29.lean). |
| What does quaternion integration buy? | [Rational normalization and price proof](work/orb-phase2-29/area/Quaternion.md), [signed rotation masks](../orb-cylinder/proofs/PrimeOrbRotation29.lean), [observation costs](../orb-cylinder/proofs/TracePrice29.lean) and [Helix error correction](../orb-cylinder/proofs/LibrarianHelixExact29.lean). |
| What else did I test? | [Graph rank](work/orb-phase2-29/GraphRank.md), [orientation](work/orb-phase2-29/Oriented.md), [random support](work/orb-phase2-29/SharpAtoms.md), [analytic errors](../orb-cylinder/proofs/OrbPairEnvelope29.lean), [strip boundary](work/orb-phase2-29/review/strip/Handoff.md), [prime estimates](work/orb-phase2-29/simultaneous/primes/Handoff.md) and [wider cylinder inventory](work/orb-phase2-29/unexpected/LeanInventory.md). |

## Reading the evidence

[Sources.tsv](Sources.tsv) records **354 source versions**. It covers the project directory, two earlier comparison inputs, the separate cylinder replay and the candidate Lean sources saved as text. Some module names occur in separate experiments. The relative path and SHA-256 identify a source. Evidence flags overlap.

* `local` records 287 source versions with a matching local Lean 4.37.0 receipt. I verified the source and all captured object parts by hash at export. These were focused checks using shared imports. The public sources use LF. `local_sha256` describes the original bytes, which can include CRLF. The original library paths stay on the development machine.
* `engine` records 40 project files matched by original byte hash to successful [rank and digit](https://github.com/NuckyDucky/Lean-Research-Engine/actions/runs/52446495444) or [merge](https://github.com/NuckyDucky/Lean-Research-Engine/actions/runs/52446872338) runs. [EngineRuns.json](EngineRuns.json) retains the matching records.
* `cylinder-1` records the 16 files in [the first cylinder run](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/actions/runs/52448391753). The [checked summary](work/orb-phase2-29/host/results/52448391753/checked.json) gives the archive digest, 225 modules, 4,779 replayed declarations and 74 axiom reports.
* `cylinder-2` identifies 71 authored or supporting files in [the successful extended replay](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/actions/runs/52451259566). The [checked summary](work/orb-phase2-29/host/results/52451259566/checked.json) records all 344 modules, 7,526 replayed declarations, 3,620 public theorems, 68 jointly imported roots and 409 requested axiom reports. There were 128 compiler warnings across the full run, 110 in the 71 files. They include deprecated names and linter suggestions. See the [source plan](../orb-cylinder/Proofs.json), [replay program](../orb-cylinder/Replay.py) and [branch-specific workflow](../../.github/workflows/orb-cylinder-437.yml).
* `draft` marks 44 candidate source versions without a matched success in this export. I saved them as text in [drafts](drafts) with the earlier fragments and superseded versions. A failed first periodic proof and the later [checked replacement](work/orb-librarian-periodic29/PrimeOrbPeriodic29.lean) have separate entries. The Toom schedule draft is named `PrimeOrbToomNear29`. The checked span proof is `PrimeOrbNear29`.

[Axioms.json](Axioms.json) indexes selected output from 255 local logs. Each report retains theorem names and printed axioms. I have kept the original log hash separately from the excerpt. A matching report on one theorem says nothing about the axioms of an unrelated theorem in the module. The only allowed names for these checks are `propext`, `Classical.choice` and `Quot.sound`.

## Hosted evidence

The larger run includes the smaller run's entire module list. I checked both evidence ZIPs against their GitHub SHA-256 digests and compared each module's bytes with the corresponding Git commit. I also checked the log for each module, the joint imports, the compiler and Mathlib revisions and the ordered axiom requests. These ZIP files contain the original public reports and compiler output. They contain no compiled libraries.

| Snapshot | Lean sources at the tested commit | Immutable copy of the run output |
|---|---|---|
| Initial | [dbc76338](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/tree/dbc76338d1ebd8ddf040eb0bc9c9541e60d08182/verification/orb-cylinder) | [225-module evidence](work/orb-phase2-29/host/results/52448391753/cylinder-evidence.zip) |
| Extended | [e8e8421a](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/tree/e8e8421a339522eddff219697e01157344981134/verification/orb-cylinder) | [344-module evidence](work/orb-phase2-29/host/results/52451259566/cylinder-evidence.zip) |

## Offline verification

From this directory run `python -I -B Check.py` under Python 3.10 or newer. It checks the published source files, the recorded axiom excerpts, both hosted evidence archives and their per-module reports, the graph digests, every graph edge index, the twelve reached sets, all 66 comparisons, and the shortest prefixes entering the old supplier set. The combined graph has 94,380 vertices and 2,653,442 directed edges. It came from locally loaded Lean objects. This check inspects saved data and never launches Lean.

[The original pinned replay](../liu-cylinder/research/prime-orb/README.md) supplies the historical environment. In this archive independent experiments have different import groups. The 354 rows do not constitute a single Lake project. The [cylinder replay](../orb-cylinder/Replay.py) checks only the modules in its plan. The comparison uses [OpenAI math at 0a7d702](https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1), including Apache-2.0 material and adaptations identified in the sources.

## Using the notebooks

The [topic index](Topics.md) links the written notes. These are working notes in the order the questions arose. A conditional calculation, a finite experiment and a theorem in a checked file have different scopes. Earlier references to private builds, failures, proposed tests or queues describe the time of writing. Use the source table and the later reports to establish which versions were checked. Computer-specific import lists, private receipts, credentials, build products, third-party paper copies and administrative messages are excluded. Some links to those files have been rendered as plain references. Scripts that relied on that original working environment are historical examples.

I have retained the signed budget \(u+v\le w\) as an open research constraint. An upper bound for a particular reading cannot recover it. Every uniform guarantee in the direct construction still needs the actual width contract.
