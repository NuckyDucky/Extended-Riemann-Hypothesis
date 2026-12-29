# Fourth-batch finite review

Run at ERH-Local with existing input manifests present.

```powershell
& "$HOME/.cache/codex-runtimes/codex-primary-runtime/dependencies/python/python.exe" -B work/orb-librarian-review29/check.py
```

The checker uses standard-library Python and reads existing files. To run the finite portion separately, import check.py and call check() with assertions enabled.

* For all 922 feasible nonloop profiles through width four, both orientations gave the expected face-index tuples exactly once. The loops over 466,206 padded indices retained 74,202 assignments across both orientations. The 1,973 restore-index comparisons matched. This uses concrete bit packing as a representative bijection, tests full basis indexing and one asymmetric signed evaluation per profile, and does not enumerate arbitrary polygon kernels.
* The signed bit identity matched on all 69,905 external tuples through width four and all 6,561 height-one signed local bit tables. Through width nine, 1,047 positive-diagonal profiles needed a residual bit after orienting the larger diagonal first. Of those, 952 had unequal diagonals. A direct route for the larger diagonal minus one fit at width w−1 in each case. The count is 2 times 2^(min−1). The case min = 0 cannot supply a bit from that side. The checks test arithmetic and the signed identity separately.
* All 6,240 sampled scale cases and 618,850 quotient-threshold cases passed, including J>w. At D=1, T=4, w=16, H=1, d=8 and k=4, the fourth power of 33 needs 21 bits with only four available. Keep the extra growth hypothesis of PrimeOrbEvery29.allocate. This example checks the count alone.
* The 12 component logs contained 54 allowed axiom reports. The three join manifests covered 16 distinct source/receipt/artifact entries including seven requested modules. Catalogue hardlinks refer to the objects437 pool file. Checked captures are separately hash-matched. Broad, Consumer, Scale, Sum and Weight had complete logs outside those three manifests. This review does not establish graph independence or a fresh replay.

Trace and Local retain loop tests in the weight. Faces and Consumer take fixed encodings of single labels. Broad instead encodes both coordinates and uses width 32*w. PolygonTerms.of_sides requires four nonloop loads, while four_terms takes all incident loads ≤w. SixTurn exchanges wire order and transposes the tables. The parity minimum is specific to direct routing. Scale and Sum fix the assembled list before input values. Weight.external accepts real multipliers. Weight.dyadic moves powers of two into the exponent. The integer read and Binary requirement of CylinderTest.Tests are separate from Small.
