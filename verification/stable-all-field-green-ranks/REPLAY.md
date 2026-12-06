# All-field green-rank area on Lean 4.35

The original `FieldTarget.fieldGreenRankArea_eq` regroups a field’s
clipped positive-area cells by its own green ranks. The original
`FieldTarget.allRH_of_twelfth_root_sextic_overfield_green_rank_area`
deduces Dedekind RH for arbitrary number fields from the stated cofinal
area bound on rational Galois fields containing the sextic and a primitive
twelfth root of unity. The original `AllFieldGreenRanks.lean` is byte-identical
to the archive. The three preceding scopes retain the original proof bodies
needed for centered area and Galois descent.

All four scopes compiled and independently replayed on Windows with Lean
`eb6cafb7290e8bd5f2937522d8d804f58f02bafc` and Mathlib
`56a005855ea17e0b0958f73ec801ae140b0a1679`. All seven named reports use only
`propext`, `Classical.choice`, and `Quot.sound`. The isolated scopes
reuse the historical theorem names and stay outside the shared Lake
configuration.

Verify the retained source blocks, pins, and recorded proof evidence from
the repository root.

```sh
python3 verification/stable-all-field-green-ranks/replay.py check
(cd verification/stable-all-field-green-ranks && sha256sum -c payload.sha256)
```

The Linux replay extends the completed [Prime Horn replay](../stable-prime-horn-all-ranks/README.md)
using its pinned package at `d4041009f881175d5b8d3a0a63eeba47e12dd251`.
Keep that job’s disposable working directory and its public Lake objects.
Pass its directory and a new output path to this extension.

```sh
python3 verification/stable-all-field-green-ranks/replay.py replay \
  --prime-work /path/to/prime-horn-work --work /path/to/new-field-work
```

The extension uses 1,230 public proof inputs already built for Prime Horn.
It checks that those inputs are available and then uses Lake to build the
two additional pinned Kummer modules in the same disposable public base.
It compiles and kernel-replays the four field scopes in a separate object
directory. The result is `scoped-receipts.json` in the extension’s working
directory. Complete the Prime Horn Linux replay before running this step.
