# Seven green primes and the finite 829 window

Stable Lean 4.35.0 on Windows compiled and independently kernel-replayed both
scopes. The five named theorem reports use only `propext`, `Classical.choice`,
and `Quot.sound`.

The seven-green theorem retains its exact archived proof and uses the checked
displayed-three classification from `verification/stable-split-at-59`. The
whole `PrimeHornFlip829.lean` preserves its archived bytes, including the
integer-product sign change and the strict positivity of the joined minimum.
It uses the published outside-in area scope and the checked `PrimeHornFlipData`
integer table. `plan.json` records the source ranges and exact prerequisite
object hashes.

Use Python 3.12 or later from a checkout with the pinned archive history.
`check` verifies the sources and proof logs without launching Lean.

```text
python verification/stable-prime-cylinder-finite/replay.py check
```

`check-objects` also takes the three sealed Windows input trees: SplitAt59,
the all-ranks area scope, and the single integer-table proof object. The warm
replay builds and independently checks one module at a time with the original
3,500 MiB cap. It waits for 12 GiB free physical RAM and 14 GiB commit headroom.

```text
python verification/stable-prime-cylinder-finite/replay.py replay --split SPLIT_OBJECTS --area AREA_OBJECTS --table FLIP_DATA_OBJECTS --project PINNED_PACKAGE_CACHE --lean RELEASE_LEAN_EXE --work NEW_DIRECTORY
```

A cold Linux replay of the combined supplier graph remains untested.
