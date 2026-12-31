# Discriminant −23 counts

Run from ERH-Local using the preflight and single-file shared gate.

```powershell
$d = 'work/orb-lean31/Descent31'
$libs = Get-Content "$d/Libs.json" -Raw | ConvertFrom-Json
& .\L37\Check-SharedLean.ps1
& .\L37\Check-SharedLean.ps1 -Source (Resolve-Path "$d/Descent31.lean") -ProjectLib $libs
```

The ordered libraries combine Pin.json and ../Proofs/TurnPin.json, sharing the unified library once. The proof uses existing Ellipse.prime_decomposition, exceptional_power, HelixSign29.raw, split_mark and residue_iff_nonquiet. It adapts the first theorem of L37/revision-work/verification/cylinder-channels/source/Discriminant23QuadraticResidue.lean and checks the quadratic, ideal and sextic sections from work/orb-librarian-helix-sign29 in the same source.

For each prime p write A and B for the integer representation counts and R for discriminant23CubicRootCount. The two formulas use the expanded definitions of Fourth31.mark and Fourth31.turns, so applying them to the corresponding named definitions takes only unfolding. No import of OrbFourth31 or use of the geometric rotation argument is needed. The turn here is the coefficient before dLog. The formula includes the extra unit at 23, where A = 2, B = 0 and R = 2. This differs from the older omission of the ramified prime. For 2 and 3 both counts and R are evaluated individually by small.
