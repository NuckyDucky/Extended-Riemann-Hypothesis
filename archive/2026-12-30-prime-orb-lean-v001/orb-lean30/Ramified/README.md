# Residue mass at 23

Ramified.lean is the private integration source. Public names are PrimeOrb.Continuous.lower_23_mass and PrimeOrb.Continuous.upper_23_mass. They refer to FieldTarget.residueDegreeMass, with base ℤ and fields (FieldTarget.discriminant23QuadraticSubfield : Type) and FieldTarget.Discriminant23GaloisField. Both statements quantify over all natural k, including zero. Each inertia degree here equals 1, and 1 divides every exponent.

The quadratic proof uses the square of the ramified generator and maximality to identify the singleton over (23) in ℤ directly. Absolute norm gives degree one. Compare work/price-publish23/validation/dottie-score/dedekind-mixed-theta/Discriminant23RamifiedPrime.lean:94–133, whose base ring is the integers of ℚ. The sextic proof adapts work/lean-night/proofs/IdentityField.lean:125–196, with prior standard reports at work/lean-night/local/objects/f82e435bb4e14d456971/IdentityField.log:6–8. The paired class weight forces the relative inertia degree at the principal ramified ideal. The relative prime count gives three primes, and the norm identity transfers degree one to ℤ. This is a local coefficient statement only.

The source imports and direct library hashes appear in ImportDigests.json. The libraries are exactly the ordered project_libs from work/orb-lean30/Intervals/Front.json, revision 4761b68fa658b332ce2501dd745bfbacbd68d008f88612575b2816a2f957000b. Use the shared 4.37 checker from the workspace root.

```powershell
$libs=(Get-Content work/orb-lean30/Intervals/Front.json | ConvertFrom-Json).project_libs
& .\L37\Check-SharedLean.ps1 -ProjectLib $libs -Source (Resolve-Path work/orb-lean30/Ramified/Ramified.lean)
```

Checks2.log lines 1–5 record exit 0 and only propext, Classical.choice and Quot.sound for the two requested declarations at lines 54 and 101. Checks1.log is a failed intermediate attempt. This is a direct Lean check with pinned inputs, without a separate transitive graph audit.
