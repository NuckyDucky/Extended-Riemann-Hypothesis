# Two extra columns and the degree-four tests

[PrimeOrb.TwoExtra.scans](PrimeOrbTwoExtraScans29.lean) composes [through](../orb-det-main29/PrimeOrbTwoExtra29.lean) and [joined](../orb-phase2-29/simultaneous/flags-join/PrimeOrbFlagScans29.lean). Its assumptions are 3 ≤ w, t : Fin r → Term w, ∀ i, Binary (t i), and r ≤ w+2. Its conclusion is Marked 33 t ∧ Doubled 33 t ∧ Shared 33 t. The individual results are PrimeOrb.TwoExtra.marked, PrimeOrb.TwoExtra.doubled and PrimeOrb.TwoExtra.shared.

The Shared witness is one integer mark bounded pointwise by 2^(33w). Every listed reading commutes through degree four in both the fixed and balanced tests. On the target the fixed test has unequal degree-four coefficients and the balanced test fails commutation through degree four. This conclusion concerns degree-four tests. A nonzero two-mask response determinant would require separate reasoning.

## Evidence

The [successful guard log](../../reports/orb-det-scans29/PrimeOrbTwoExtraScans29-2.log) contains the four axiom lists and four type-and-value walks. All reached the ten small width branches, the large width theorem, the separation supplier and the scan identities, with no missing names. The joint root reached 26,210 names including itself and the three projections each reached 26,211. The 19 exclusions are explicit in the source. Term.width and CylinderTest.read_bound were reached. AxisTables.capacity was absent. All four roots have only propext, Classical.choice and Quot.sound.

`Prepare.ps1` checks the original ordered primary inputs and hashes 31 direct input receipts and 836 overlapping compiled objects. `References.json` and `Overlaps.json` give the individual records. The first development check failed while loading SuperZeta.MemePrecision with the unified tree first. The successful order places the complete SuperZeta tree first. Each original list occurs in order within `Inputs.json`, with one exact directory repeated because the two supplied lists order Halves and Eighths oppositely. There are 36 distinct directories and 4,649 distinct compiled module paths.

`Verify.ps1` checks the new receipt, library order, object and log, then records current catalogue status. `Checks.json` records that evidence. `ScanLibraries.json` appends the verified output directory to the successful ordered inputs for downstream consumers. All checks used the shared Lean 4.37.0 guard. The receipt and walks concern the checked application in these imports. A fresh replay of all suppliers is separate.
