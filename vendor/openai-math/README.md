# Historical sources for the Lean 4.35 comparison

The 4.37 revision omits the 1,009 OpenAI Lean files from this directory. Their original versions remain accessible in the [pinned 4.35 checkout](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/tree/6584c1cadce594c7926352edd0c0600e93ffeaf4/vendor/openai-math) and [upstream](https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean). The [license](lean/LICENSE) and [SHA-256 source inventory](../../verification/cylinder-channels/comparison/axis/evidence/sources.json) preserve attribution and provenance.

Our [Lean 4.35 port](../../verification/public-comparison/port435.json) and the later selections run in a separate output directory. The final source build stages 798 OpenAI modules. The proof of `FieldTarget.FiniteGrid.supplied_erh` reaches declarations from 761 of them. The [argument guide](../../verification/cylinder-channels/comparison/axis/collision/radix/phase/ARGUMENTS.md) identifies which results we use.

Use the [original checkout](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/tree/6584c1cadce594c7926352edd0c0600e93ffeaf4/standalone) for the historical source reconstruction. See the [4.37 runner](../../verification/lean437/README.md) for this branch.
