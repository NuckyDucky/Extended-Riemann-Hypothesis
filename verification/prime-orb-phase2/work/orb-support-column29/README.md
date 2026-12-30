# Prime Orb signed column estimates

The `orb-width` priority identified the column estimate as one of four live uses of the width projection. The results below apply to that numerical step. They do not remove the legal-family hypothesis in a price proof.

## What changed

In `PrimeOrb.Column`, each orientation pairs two neighboring faces. Sum over their shared index **before** taking absolute values. For each pair of exposed internal indices, multiply the two sums of absolute pair readings over external letters, and add over exposed indices. The cheaper orientation gives `charge`. Different terms may choose different orientations.

* `sum_le` bounds the sum of absolute integer readings over all external quadruples by this charge. Arbitrary integer entries are allowed. The first orientation uses `CylinderShop.trace_split`, and `split` proves the other directly.
* `charge_le` bounds the charge by `2^(4*w+2*(u+v))` for binary tables, without using a comparison with w.
* `strict_gain` gives, for each w ≥ 2, a full-width binary term. The construction uses balanced signs and a single sign reversal at each letter. Every entry in every face has magnitude one and every reading has magnitude four. The charge equals the actual sum `2^(4*w+2)`. The other orientation costs `2^(6*w)`, yielding a factor `2^(2*w-2)`. This example establishes a strict improvement in the estimate only. It does not exhibit a family failing separation.
* `rounding` uses a common denominator. `independent` allows any positive denominators `D j`, with no common-base restriction. Let Q be positive and `(4*w+3)*Q² ≤ 2^(C*w)`. If `¬ Separates C t` and each `D j > (4*w+3)*Q*charge (t j)`, one list of coefficients `0 ≤ c j < Q*D j` gives error at most `1/Q` modulo Q simultaneously for all quadruples. The proof scales by the product of the other denominators, applies the existing grid theorem and reduces each coefficient modulo its own period.
* `dyadic` takes w ≥ 5 and `¬ Separates (2*A+1) t`. If each charge is at most `2^(n j)`, use denominator `2^((A+1)*w+n j)` and coefficient bound `c j < 2^((2*A+1)*w+n j)`, at error `2^(-A*w)` modulo `2^(A*w)`. Taking all `n j = 6*w` recovers the original numerical grid. Smaller exponents need a corresponding column estimate. Uniform savings on a failed family and the later legal scaling and patch steps remain separate obligations.

## Evidence

All three checks used the guarded `L37/Check-SharedLean.ps1` on Lean 4.37.0. `GridPin.json` selects the loaded PrimeOrbGrid29 library and the ordered project libraries. Subsequent checks reused immutable artifact paths from the previous successful local checks, after these same ordered libraries.

| Source | Imports | Additional artifact pin | Passing log | Declarations visited |
|---|---|---|---|---:|
| PrimeOrbColumn29.lean | PrimeOrbGrid29 | none | PrimeOrbColumn29-3.log | 28,668 |
| PrimeOrbColumnGrid29.lean | PrimeOrbColumn29 | ColumnPin.json | PrimeOrbColumnGrid29-1.log | 28,535 |
| PrimeOrbColumnDyadic29.lean | PrimeOrbColumnGrid29 | ColumnGridPin.json | PrimeOrbColumnDyadic29-1.log | 28,538 |

Each source ends with a kernel-environment walk via `getUsedConstantsAsSet` including the roots and type dependencies. The first walk takes the union for `charge_le`, `strict_gain` and `rounding`. The others start at `independent` and `dyadic` respectively. Each found all five required constants and zero missing, and excluded the same 20 names listed in the source, including `Term.width`, `AxisTables.capacity`, `CylinderShop.flip`, the old column bound and old pricing routes. All printed axiom sets contain only propext, Classical.choice and Quot.sound. The constructor of Term still carries legality.

The three-module receipt is in `ColumnDyadicPin.json`. Extraction was pending at handoff. These checks give local Lean and graph evidence for the stated imports, without claiming an independent replay or a proof of the original price endpoint. `Checks.json` records the verified hashes. Earlier numbered logs are failed development attempts.
