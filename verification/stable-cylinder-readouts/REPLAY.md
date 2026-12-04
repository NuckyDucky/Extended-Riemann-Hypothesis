# Original cylinder readout and prime-pair proofs

Stable Lean 4.35.0 on Windows built and independently kernel-replayed the six
scopes in `plan.json`. The 60 named axiom reports use only Lean's standard
`propext`, `Classical.choice`, and `Quot.sound` axioms or a subset of them.

Three files preserve every archived source byte. `PrimeHornPhaseCylinders`
adds the explicit `PrimeHornSexticWindow` import needed by the published area
scope. `CylinderPrimePairOverlap` imports the exact arithmetic slice it calls.
Its helper retains the original coefficient, cubic score, theta score, and
displayed-root proof declarations. The retained body hashes refer to archive
commit `2636a3adecd9f8a2f4802e239291e1aa0fd47dc6`. These slices use a separate
object directory since the full archived modules own some of the same names.

Use Python 3.12 or later and a checkout with the pinned history. Run the source
and receipt check from the repository root without starting Lean.

```text
python verification/stable-cylinder-readouts/replay.py check
```

The `check-objects` action also takes `--area` and `--support`. The area tree is
the exact Windows graph underlying `verification/stable-prime-horn-all-ranks`.
The support tree contains the matching `QuaternionPlaceMatrices` and
`PrimeHornCoordinates` object families. The warm replay verifies both full tree
seals, selects the same pinned package cache as the sextic root-window replay,
and runs one Lean process at a time. The successful cap is 3,500 MiB for five
scopes and 5,500 MiB for `PrimeHornPhaseCylinders`, whose typed memory failure at
3,500 MiB is retained. Replay waits for 12 GiB of free physical RAM and 14 GiB of
commit headroom before each compile or checker process.

```text
python verification/stable-cylinder-readouts/replay.py replay --area AREA_OBJECTS --support SUPPORT_OBJECTS --project PINNED_PACKAGE_CACHE --lean RELEASE_LEAN_EXE --work NEW_DIRECTORY
```

The reported Windows proofs use the two exact object trees. A cold Linux replay
of this combined source path remains untested.

[The fresh Windows replay](fresh-windows-replay.json) matched all six original compiled object families, build logs, kernel logs and every named axiom report.
