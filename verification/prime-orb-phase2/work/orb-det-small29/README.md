# Two small widths via strict ordered cuts

All legal binary lists of length w+2 separate at height 33 for w = 3 and w = 5. The original integer mask bound is |f(x)| ≤ 2^(33w). Neither result assumes an exact expansion, a separator, a successful cut or any particular placement of the internal widths.

## Why strict room is enough

For w between 3 and 12, [Minor.small_iff](../orb-det-patch29/PrimeOrbMinorExact29.lean) turns failure at 33 into an exact rational expansion. [Minor.exact_excludes](../orb-det-patch29/PrimeOrbMinorExact29.lean) then forbids separators at every height. For a cut of length k in either direction, let m be the total row cost. If m < 2^w k, the integer C = 3m+1 gives (C+3)m ≤ C · 2^w k and [Ordered.binary](../orb-phase2-29/PrimeOrbOrdered29.lean) supplies a separator. The reflected test uses Rectangle.reverse_cut. Thus a failure must meet or exceed the full cost for every cut. This yields [floor_cost](PrimeOrbSmallCut29.lean) after padding u to w−v and taking the complementary placement in the reflected direction.

## The two profile arguments

Each vector gives the cost for one column as v increases from zero to w. Reflection reverses the vector. A hypothetical failure must meet the right-hand threshold for both vectors at every listed length.

| w | Columns | k | Cost per column | Threshold |
|---|---|---|---|---|
| 3 | 5 | 2 | 1, 4, 12, 3 | 16 |
| 3 | 5 | 7 | 1, 4, 16, 28 | 56 |
| 5 | 7 | 2 | 1, 4, 16, 48, 12, 3 | 64 |
| 5 | 7 | 25 | 1, 4, 16, 64, 256, 325 | 800 |

[at3](PrimeOrbSmallCut29.lean) groups the five placements by v, bounds each outer bin by four and checks the resulting linear inequalities by integer arithmetic. [at5](PrimeOrbSmallFive29.lean) first forces between one and two columns into the two central bins, then at least three into each outer pair. The unique middle column forces the outer pairs to occupy their inner bins. One orientation of the longer cut has cost 796, below 800. Only four or six single-column values per vector are evaluated in Lean. No search over signed tables enters the proof.

The [width-three lower bound](../orb-det-occ29/PrimeOrbRowFloor29.lean) is compatible with this result. The tight profile can require 53/56 of the available rows, more than 33/36 allowed by direct height-33 Ordered.binary. The exact expansion argument permits a larger temporary exponent. At width four [the companion proof](../orb-det-four29/PrimeOrbFourWidth29.lean) uses the same floor at lengths 3 and 13, forcing the exceptional occupancy 1,2,0,2,1. The second strip of Flags.padded handles that profile at b=4 and h=63 before the same reduction back to 33.

## Comparison to current Phase II results

For r = w+2, the premise 4r+5 ≤ 5w in [Ordered.five_fourths](../orb-phase2-29/PrimeOrbFifths29.lean) first holds at w = 13. Its height is 308. [RowPeak.two_more](../orb-det-occ29/full1/PrimeOrbRowsJoined29.lean) gives 33 from w = 13. The newer [two-strip heights](../orb-phase2-29/PrimeOrbShort29.lean) address larger asymptotic lists. Substituting r = w+2 into their six sufficient conditions gives minimum widths 29, 56, 36, 57, 55, and 68 respectively. Those thresholds concern the supplied inequalities only. The profile proofs here use the older one-strip inequality at a temporary height, followed by the exact-expansion theorem on small lists. Direct tests at w = 3 and w = 5 have final exponents 99 and 165 on the power of two bounding each entry.

The [Phase II degree-four identity](../orb-phase2-29/simultaneous/flags-join/PrimeOrbFlagScans29.lean) accepts any separator at any height via `PrimeOrb.FlagScans.joined`. The [application](PrimeOrbSmallScans29.lean) specializes it at 33 for widths three and five. The same one mark works for all columns and the target in the calibrated and doubled tests. These full-list tests are distinct from the [two-mask response determinant](../orb-det-quat29/PrimeOrbResponseScan29.lean), which compares two degree-two ordered integrals for an omitted column and uses a further nonvanishing condition. In particular [all-one lists](../orb-det-quat29/PrimeOrbResponseOnes29.lean) have separators and zero response determinants.

## Local evidence

The nine reference sources and their existing checked objects were compared to direct receipts in `References.json`. The first two new source files use `Inputs.json` and `InputsPrimeOrbSmallFive29.json` respectively. The first combines the verified inputs for MinorExact and the loaded Ordered pin. All 395 overlapping top-level objects matched. The shared-mark application preserves the input order from ScansImport and the small-cut inputs. Its 790 overlapping top-level object comparisons matched.

The guarded Lean 4.37 checks are [at3](../../reports/orb-det-small29/PrimeOrbSmallCut29-2.log), [at5](../../reports/orb-det-small29/PrimeOrbSmallFive29-1.log), [audit](../../reports/orb-det-small29/PrimeOrbSmallAudit29-1.log), and [shared marks](../../reports/orb-det-small29/PrimeOrbSmallScans29-1.log). `Checks.json` records source, object, receipt, successful log and catalogue states as checked by `Verify.ps1`. A previous failed development attempt remains in the folder. Neither a local receipt nor these dependency walks constitute an independent replay of all imports. All audited roots use the legal width field and the binary reading bound.
