# How to reproduce the removal

The reference build is [orb-arithmetic27](../orb-arithmetic27), including the original signed proof and the three added bridges. The experimental files in this folder are separate. None of these runners installs packages, writes to a shared library, edits a hardlink, or asks Lean to accept a missing proof.

## Build and freeze

1. Run [VerifyArchive.py](VerifyArchive.py) to check the earlier Rate replay and all its original archived results. The script intercepts the checker's last two table writes and compares them to the existing files.
2. Run [prepare.py](prepare.py) on a new experiment directory after building the source modules through the existing gated project build. It checks the local source, input hashes, object files, compiler logs and allowed axiom reports, then generates [ReplaySupported.lean](ReplaySupported.lean) from the existing project replayer. The 27 roots reach every selected local module. Classic modules include separate object parts.
3. Run [delta.py](delta.py), then `Run.ps1 -Unit ReplayDelta` to replay additions to the earlier RateIndex. The [earlier mismatch](diagnostic/README.md) explains why this extra test exists.
4. Run `Run.ps1 -Unit ReplaySupported`. This step reads compiled modules as data. It imports only the toolchain and shared mathematical libraries into the fresh kernel. Every project constant is collected explicitly, including the definitions and theorem proofs used in other projects. The script refuses project axioms, placeholders, unexpected object paths and missing names. Lean's replay omits partial and unsafe declarations. The exact omitted count appears in the log. Already resident duplicates are tracked separately.
5. Run [pins.py](pins.py) and [seal.py](seal.py). The former verifies shared source and object digests against the Rate manifest and records the three additional shared modules. The latter checks the completed kernel result and writes the supported seal. It refuses to reseal a changed baseline.

For an existing sealed directory, `python -B seal.py` is read-only. Use the pinned Python runtime and Lean 4.37.0. [Run.ps1](Run.ps1) uses the shared gate exactly once for every invocation. A replay driver needs the supported files on its **lookup** path, but its actual kernel imports are the ones it checks in the Lean program. Program arguments and logs distinguish the supported replay, the delta, and the isolated replacement.

## Remove the supplier before repairing it

[withdraw.py](withdraw.py) refuses to proceed without the supported seal. It makes a working copy under `removed/source`. The original adjective “local” in the build inventory means compiled in this project. Forty-four Classic modules are local by build location but are direct ports of the upstream library. They are separated by their original source manifest. The independent stress test excludes shared project modules, and the stricter sensitivity test also excludes explicitly identified adaptation notices and declarations named in the imported namespace. No such heuristic establishes historical authorship.

The source copy comments out only disconnected import lines, then reverses those comments in memory and compares every byte with the reference file. Some files have both recoverable and blocked declarations. The source copy is a record of the interrupted proof. It is expected to contain unresolved imports or identifiers until the repair is complete.

The reference [declaration graph](supported/graph.tsv) has no header. Its zero-based row numbers are the declaration identifiers. The columns are owner module, name, theorem flag, unsafe or partial flag, used project identifiers, and identifiers present in the type. A use in both type and body is classified as a signature use. The graph includes generated instances and private helpers. Blank lists are valid.

A removed node starts a reverse dependency walk. A retained proof with a blocked dependency in its type needs a replacement concept or proof in its statement. A retained proof with an intact type and a blocked term needs a new justification. Retained nodes with neither dependency are eligible for replay. The walk continues across all nonremoved nodes. The per-target list of first missing inputs stops at the first withdrawn declaration on each path, so an internal lemma several layers inside a removed supplier is not mistaken for another immediate obligation.

The five cuts answer different questions.

| Cut | Withdrawn producer set |
| --- | --- |
| tensor | Modules under OAI.NumberTheory.Transcendence.Tensor |
| lemmas | Theorem declarations in OAI modules and the 44 direct Classic ports |
| machinery | All declarations of the same producers, including definitions |
| local | All shared project producers and the 44 direct Classic ports |
| quarantine | The local cut plus the extra namespace and adaptation exclusions |

All five are diagnostic graph computations. Only a logged kernel run is proof that a chosen set of surviving terms works in a smaller environment. [Retained.lean](Retained.lean) takes the original surviving terms out of their local objects and puts them through the kernel with only upstream libraries. It checks both the local and quarantine sets from separate clean starting environments. It never imports any project module into those environments.

## Replace one module

The first target is [Label.CenteredPrice](../../L37/port-source/work/OAI/NumberTheory/ExtendedRiemannHypothesis/Label/CenteredPrice.lean). A separate removal ledger enumerates its direct consumers before repair. The replacement keeps the old public names so consumers can remain byte-identical. The provider is identified by its module and checked proof term, not by a namespace prefix.

The isolated interface check reads the retired object's signatures as data for comparison. It rejects any transitive import of that module in the replacement environment, checks both types and universe parameters and replays the new proofs. A separate [whole-environment driver](exchange.py) redirects every edge to the new provider before opening any object for the retired module. It checks the same old consumers with the new provider in a fresh kernel. The final validation compares the before-and-after graph by name and signature dependencies, all local digests, preserved proof edges, and endpoint reachability.

These tests establish a particular dependency removal. They do not establish independence from the two retained price libraries, other upstream code, or the broader argument that motivated the public interface.

## Why a repeated name was accepted once

[Sampling's identical-helpers table](step-Sampling/identical-helpers.tsv) shows the only changed surviving owner on that step. The simplifier generated `FlexPrice.real.congr_simp` in the new provider as well as the still present Price.Basic module. The [repeat ledger](step-Sampling/repeats.tsv) records equality of both the types and the complete Lean ConstantInfo values, including the theorem proofs. This comes from the compiler's equality operation on declarations. Both still have the same dependency and type edges. The [verifier](stage.py) pins this individual name, both modules and all the required equality flags. All other owner changes still fail. The name contributes no replacement credit.

For an ordinary cumulative step, first generate the removal ledger with `stage.py Name withdraw`. Then build each listed helper against Mathlib and the new provider against its predecessors. Run CheckName in the same restricted environment, generate ReplayName with the prepare command, run the replay under the shared gate and invoke verify. A parent receipt and all listed object hashes must match. Later stages keep the earlier substitutions in their import maps. Original names are retained to preserve the exact client terms. Each replay starts with a fresh upstream environment. A successful interface comparison alone cannot establish that all those terms still check.

## Checking the new clients as a group

[The Pulse replay](ReplayPulse.log) runs all 26 new modules together, with the first five replacements in place. It checked 79,047 eligible declarations in 2,983 project modules. The [seal](clients-Pulse/sealed.json) preserves all 78,880 names from the parent graph and records the 317 additions. Its [individual paths](clients-Pulse/module-paths.tsv) and [root counts](clients-Pulse/roots.tsv) show the actual imported suppliers for each conclusion.

[The project walk](WalkPulse.log) stops at imported constants, sending the exact list of 18,499 boundary names to [the clean library walk](LibraryPulse.log). Together these cover 40,087 project names and 132,939 upstream names. There are zero missing names. The axioms were propext, Classical.choice and Quot.sound. This separation fits the original memory limit. [An independent second check](ExternalReview.md) reproduced the two sets from the export and index. The exported library list supports agreement on reached names. The counts of individual external edges come from the separate index.
