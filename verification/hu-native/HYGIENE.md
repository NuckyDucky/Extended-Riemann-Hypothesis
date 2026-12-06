# Hu native transport: constructor-layout repair and diagnostic scope

This hygiene change repairs a specific native-environment selection defect exposed by
[run 47407847312](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/actions/runs/47407847312).
It does not replace the original proof, change its theorem statement, or issue a native
provider on the strength of a diagnostic report.

## Recorded failure

The original Hecke proof export is already covered by a separate successful stable-kernel
replay. Its identity and original source/dependency pins are recorded in
[`verification/stable-hecke/export-receipt.json`](../stable-hecke/export-receipt.json)
and the adjacent accepted-export and stable-kernel receipts.

The failed native run passed the helper-definition, coefficient-proof, instance-anchor,
and completion-homomorphism checks. Its later kernel replay rejected
`HuArchived.MulEquivClass.map_mul`: the term projected a `MulHomClass F A B`, while its
archived type required the multiplicativity equation for every `f`, `a`, and `b`.
The run did not save or issue an accepted native provider.

The two pinned Mathlib definitions explain the mismatch:

- [Original Mathlib 0493595e](https://github.com/leanprover-community/mathlib4/blob/0493595ecd5da8ef14742febab99728f98e948e8/Mathlib/Algebra/Group/Equiv/Defs.lean)
  defines `MulEquivClass` with a direct `map_mul` field.
- [Stable Mathlib 56a00585](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Algebra/Group/Equiv/Defs.lean)
  defines it by extending `MulHomClass`.

The outer class type, constructor name, and number of fields alone cannot establish that
the type at a projection index is unchanged.

## Repair

`HuNativeReplay.lean` now checks every constructor type before reusing a native inductive
family. It also rechecks whether a constructor type depends on a relocated declaration
on each closure pass, and traverses the signatures of reused declarations so relocation
can propagate to their consumers.

An incompatible family is transported under the existing `HuArchived` namespace with
its original constructor/recursor information. No projection is replaced by a different
mathematical assertion. The original proof terms still have to pass the kernel.

These guards follow the existing constructor-family safeguards in
`verification/axiom-main-native/AxiomMainNativeReplay.lean`. This targeted repair can
expose another downstream disagreement. Successful native theorem acceptance remains
an execution result to obtain, rather than a conclusion of this source change.

## Execution order and acceptance

The isolated hygiene workflow first runs the small driver check:

```bash
lean -j1 --run verification/hu-native/HuNativeReplay.lean smoke
```

The expected marker is `HU_NATIVE_DRIVER_OK`. This checks that the driver elaborates and
its entry point runs on the selected runtime; it is not a replay of the Hecke proof.
The check runs before downloading the preserved full proof export.

The subsequent run authenticates the preserved original input ZIPs, builds and
independently replays the unchanged stable challenge, checks the original public helper
definitions and instance anchors, and transports the selected proof closure.

The existing acceptance chain remains in force:

1. Kernel replay of the transported declarations.
2. Revalidation of the exact original helpers and instance anchors.
3. Equality of the renamed theorem's type and proof value with the original renamed
   declaration, followed by `Kernel.isDefEqGuarded` against the unchanged
   `HeckeSevenEighths.heckeL_zeroFreeStatement`.
4. The standard-axiom check and saving of `HuTransportedProof.olean`.
5. Separate named kernel replay of that object and of `HeckeSevenEighthsSolution`.
6. `native_gate.py issue`, which checks the exact source, theorem/anchor/helper markers,
   axiom reports, and independent replay markers before writing
   `native-proof-receipt.json` with `accepted: true`.

The helper, anchor, target, axiom, and provider gates are unchanged. The hygiene workflow
uses its own trigger and concurrency group so it does not restart the AxiomMain work.

## Diagnostic files

Setting `HU_NATIVE_DIAGNOSTICS` to a writable directory enables these reports:

| File | Meaning |
| --- | --- |
| `constructor-layout-before.json` | Original and native `MulEquivClass`/`AddEquivClass` families before closure selection. |
| `constructor-layout-selected.json` | The same declarations after closure selection, with selected/relocated flags and original, native, and renamed types. |
| `replay-status.json` | Last recorded replay stage, whether in-memory kernel replay completed, whether all post-replay gates completed, and an error string where available. |

Declaration reports retain universe parameters, full raw type/proof expressions, and
constructor ownership. They are small targeted reports, not a copy of the full export.
An absent diagnostic class is recorded as absent rather than becoming an additional
proof obligation.

All these reports deliberately retain `accepted: false`. Even the stage
`native-object-saved` precedes the separate native object/entry replay and provider
issuance. The accepted provider receipt is the separate `native-proof-receipt.json`.
The workflow retains diagnostic reports, existing authentication records, resource
measurements, and logs for 30 days.

If kernel replay itself fails, the driver cannot promise a completed `.olean` checkpoint:
the replay API has not returned a checked environment. The diagnostic files preserve
the selection and mismatch evidence for that case. They are never treated as accepted
proof inputs.

## Validation scope

The source change was independently reviewed for constructor-family propagation and
preservation of the existing gates. Local preparation compared the protected declaration
bodies with the pinned failed driver and found them unchanged. No local Lean build or
kernel replay was performed during preparation. The workflow's cheap driver check and
subsequent receipts provide the execution evidence for the published revision.
