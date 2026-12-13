# Source and proof credits

The kernel export is the elaborated proof of `FieldTarget.FiniteGrid.supplied_erh` in Nick Scott's Extended Riemann Hypothesis project. The project combines its own work with third-party definitions and proofs. The export contains their Lean expressions in a different representation, including the adaptations used by this project. All upstream rights and attribution remain with the respective authors.

The source companion collects the corresponding human-readable files by module name. It uses LF line endings. Entries labelled `grid` in `modules.tsv` are the project's selected build versions, including changes to upstream OpenAI sources for Lean 4.35, import selection and proof adaptation. The originals are in `vendor/openai-math/lean`. The modules under `vendor/class-field-theory` and `vendor/dedekind-zeta-zero-free` include project adaptations documented in those directories.

* OpenAI math, revision `0a7d702ba75db81ba09de7600adeefcd637588c1`, Apache 2.0. See the original license, the port recipe and the argument guide in this repository.
* AxiomMath DedekindZetaZeroFree and the accompanying class-field library, revision `09afbb4ce6570c1615d58509dc197fc9f0956b7d`, Apache 2.0. The vendored directories give the revisions and adaptations.
* GRH compact edition, Copyright 2026 Anthropic, PBC, based on the work of Levent Alpöge, revision `72fead102f663d5c7a407964a13dc0cf9d977207`. See its NOTICE and ATTRIBUTION.md.
* Lean 4.35.0, the Lean authors, commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`. Mathlib, Batteries and Aesop, their respective authors, at the revisions recorded in `lake-manifest.json`. These sources are distributed under Apache 2.0.

The source archive includes copies of the applicable licenses, credits and the module index. The project guide in `verification/cylinder-channels/comparison/axis/collision/radix/phase/ARGUMENTS.md` describes the mathematical dependencies.
