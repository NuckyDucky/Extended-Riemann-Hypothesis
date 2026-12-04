# Prime Horn all-ranks area on Lean 4.35

The isolated proof builds the original `PrimeHorn.AllRanks.area_eq_full_window`,
`area_le_gap_sq`, and `cofinal_green_rank_area_iff`. It also replays
`area_eq_sextic_volume` and `cut_hits_every_green_rank`, using the original
integer-shell identity `SuperZetaResearch.LiuComparison.exactTraceReading_eq`.
Stable Lean compiled and independently kernel-replayed all 22 scoped modules
on Windows. The 40 named axiom reports include only `propext`,
`Classical.choice`, and `Quot.sound`.

`plan.json` records each archive source, exact retained line blocks, scope
and import changes, original declaration hashes, and Windows proof receipts.
The archived sources are pinned at `adc23ed8c072876f94a23f4ff1e708b23aa28673`.
The selected declarations keep their original names. The ordered-path
arithmetic prefix is a separate helper module, and the remaining cuts
retain the historical module names. The source cuts omit later declarations
outside this area proof. Run the slices in isolation so their shared
declaration names do not collide with the full historical modules.

Use Python 3.12 or later and a checkout with both pinned commits available.
From the repository root, verify the source cuts and saved evidence with

```sh
python3 verification/stable-prime-horn-all-ranks/replay.py check
(cd verification/stable-prime-horn-all-ranks && sha256sum -c payload.sha256)
```

For a fresh x86-64 Linux replay, install the pinned Lean release through elan
and choose a new working directory.

```sh
elan toolchain install leanprover/lean4:v4.35.0
python3 verification/stable-prime-horn-all-ranks/replay.py replay --work /path/to/new-work-dir
```

The replay extracts public base `0831eb71d0f4cbfce051e4876e1b2cfb55f813d9` and
uses Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. It reads 1,266 pinned
project sources, including 16 hash-checked Landau sources fetched from
`Deicyde/riemann-hypothesis` at `ba2a065656ec7c638baa601994de3e0245ff6665`.
Lean parses the complete import plan before Lake builds the public inputs in
dependency order. The slices then compile and replay one at a time in a
separate object directory. The final result is `scoped-receipts.json` in the
working directory.
