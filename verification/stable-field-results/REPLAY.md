# The archived FieldResults entry point on Lean 4.35

This package preserves the complete `FieldResults.lean` and
`CylinderDyadicWindows.lean` source bytes from commit
`2636a3adecd9f8a2f4802e239291e1aa0fd47dc6`. It includes the original
`sexticRH_of_pair_budget` and the exports for the axis, joined rank area,
pair overlap, linked abelian fields, and all-field dyadic cylinders.

The scoped prerequisites retain the archived rank-area criterion, conjugate
trace identity, tensor weight, relative-area descent, and Dirichlet applications.
The Dirichlet applications import the already checked compact comparison and
published Dirichlet result with the same proof bodies as the archive. The
scoped import headers resolve the checked providers without creating another
copy of their shared declarations. The retained byte ranges and source hashes
are in `plan.json`.

Use Python 3.12 or newer and a checkout that includes the pinned history. From
the repository root, check the exact source slices, named build logs, and kernel
replay receipts without launching Lean.

```text
python verification/stable-field-results/replay.py check
```

For a warm Windows replay, use the two sealed object trees: the combined field
suppliers and the separate original compact Dirichlet cache. Run `check-objects`
with `--field` and `--compact` to verify them without a proof process. The
combined field tree contains the checked area, sextic bridge, cylinder readout,
pair, direct abelian, and all-field descent inputs for this entry point. The
replay uses one Lean child capped at 5,500 MiB and waits for 12 GiB free physical
RAM and 14 GiB commit headroom at every launch. Its outputs stay in a new
directory.

```text
python verification/stable-field-results/replay.py replay --field FIELD_OBJECTS --compact COMPACT_OBJECTS --project PINNED_PACKAGE_CACHE --lean RELEASE_LEAN_EXE --work NEW_DIRECTORY
```

The receipt records exact Windows proof objects and named axiom reports. A
cold Linux rebuild of the combined field-supplier graph remains untested.

[The fresh wrapper receipt](fresh-windows-replay.json) records the independent run of all seven modules. The object families and all 14 build and kernel logs matched the original accepted bytes.
