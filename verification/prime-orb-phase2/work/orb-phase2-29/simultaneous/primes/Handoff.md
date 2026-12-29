# Prime proofs for overnight replay

Use Lean 4.37.0 and the ordered libraries in `../../unexpected/Pin.json` for local checks. The CI source list follows. Entries use the stem between `PrimeOrb` and `29.lean`, with the passing log suffix. The checks used the shared queue. Every listed `#print axioms` result uses only `propext`, `Classical.choice`, and `Quot.sound`. These are focused local checks. Hosted replay is separate.

| Module | Log | What passed |
| --- | --- | --- |
| Reciprocal | -1 | Exact dyadic carries, decoded rows and paint below the square cutoff, reciprocal error and Gaussian translation. |
| OddRows | -1 | Integer inverse for odd marks in any additive commutative group. |
| OddSlots | -2 | One list of integer weights, range and count at most R + floor(R/2). Imports OddRows. |
| Rotation | -2 | Hamilton products, exact rotation mask and quantitative stability. Also needs PrimeOrbQuaternionProduct29 and its dependencies. |
| PrimeBarrier | -2 | Simultaneous transport, redistribution, target gap and binary rounding as finite implications. |
| Mesh | -3 | Entire Gaussian extrapolation from separated samples with Taylor, noise and cutoff bounds. |
| RotationLimits | -2 | Sharp rotation count under uniform tolerance and the sharp Boolean threshold without a top-degree coefficient. |
| OddNoise | -2 | Total absolute integer weight at most R + floor(log₂ R) floor(R/2). Imports OddSlots. |

Eight passed modules and 55 printed roots. See `Checked.csv` for the source and log hashes.

## Remaining scope

* `PrimeOrbOddPrimes29.lean.draft` is untested first-stage work on the full valuation formula and odd prime powers. It still needs exponent Möbius inversion, row-cost estimates and the final decoded-row application. The general odd-model sharp lower bounds and minimax claims in OddInverse.md remain written.
* The finite PrimeBarrier lemmas still require the chain of cells and a supply of prime mass. The Guth–Maynard short-interval input is separate and has no proof here. No unconditional asymptotic prime barrier follows from these files alone.
* Mesh and Reciprocal still need the joint Gaussian mesh parameters, support margins, mass bounds and asymptotic error estimates from MeshTilt.md.
* `drafts/*.txt` are superseded intermediate excerpts. Do not compile them. Use the successful log suffixes above. Older diagnostics belong to earlier sources.
