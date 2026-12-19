# Rechecking the finite-grid proof under Lean 4.37.0

For the separate 4.37 source port against current Mathlib, see [rebuilding the historical proof](source/README.md). Both checks preserve the original tensor argument.

The target is `FieldTarget.FiniteGrid.supplied_erh : ExtendedRiemannHypothesis.Statement`. This verification keeps the [4.35.0 proof archive](../../standalone/README.md) intact and uses the 4.37.0 kernel to check it. The [source theorem](../cylinder-channels/comparison/axis/collision/radix/phase/grid/FiniteGridERH.lean) concludes with `conclusion supplied_line`.

Use Python 3.10 or newer with the standard `lzma` module and stock Lean 4.37.0. With Elan, first run `elan toolchain install leanprover/lean4:v4.37.0`. Alternatively set `LEAN437_BIN` to the bin directory. Run either command from the repository root.

```sh
python -I -B verification/finite-grid-437/verify.py --archive-only
python -I -B verification/finite-grid-437/verify.py --out grid-437
```

The first command checks the original stream directly in an empty environment. The second builds a fresh 4.37.0 library and re-elaborates the concluding theorem. Choose a new output directory or omit `--out` to use temporary files. Once the toolchain is installed both commands run offline. Keep several GiB free for the two exports and the rebuilt module.

1. Both checks use the [original verifier](../../standalone/verify.py) to check the 19 compressed parts, complete export, statement prefix, root type and axiom inventory.
2. [RebuildBase.lean](RebuildBase.lean) checks the original terms in an empty 4.37 kernel and checks the regenerated quotient declarations. It saves a zero-import module **without** `supplied_erh`.
3. [FiniteGridERH.lean](FiniteGridERH.lean) compiles the concluding theorem against that module. The verifier requests a new export for that theorem alone and checks it with the stock 4.37 `leanchecker --from-export` in a second empty environment.

## What the result covers

The historical library definitions, including its Mathlib definitions and credited [external results](../../standalone/NOTICE.md), travel with the archived terms. The only fresh source theorem in this check is the final application. The [source check](source/README.md) re-elaborates the supporting modules needed by this target against the new Mathlib. The [4.37 cylinder route](../liu-cylinder/research/README.md#the-exact-all-field-target) checks independent equivalences against the current target. This archived proof does not remove the original dependencies from those mathematical arguments.
