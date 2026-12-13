# OpenAI Lean sources for the finite-grid proof

This directory contains the 1,009 original Lean input files that our reconstruction checks from [openai/math at 0a7d702b](https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean). We preserve their contents with LF line endings and include the [upstream license](lean/LICENSE). The [source inventory](../../verification/cylinder-channels/comparison/axis/evidence/sources.json) records the upstream SHA-256 for each module.

Our [Lean 4.35 port](../../verification/public-comparison/port435.json) and the later selections run in a separate output directory. The final source build stages 798 OpenAI modules. The proof of `FieldTarget.FiniteGrid.supplied_erh` reaches declarations from 761 of them. The [argument guide](../../verification/cylinder-channels/comparison/axis/collision/radix/phase/ARGUMENTS.md) identifies which results we use.

See [standalone verification](../../standalone/README.md) for the offline kernel check and source reconstruction commands.
