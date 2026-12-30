# Width tests with common witnesses

All new names live in `PrimeOrb.PatchGap.Joint`. Write H, V, X for the horizontal, vertical and crossing potentials of a four-site placement. The earlier `Minimum.Pass p k j u v` tests

\[
u H + v V + j \le k X.
\]

The widths are arbitrary natural numbers. No bundled width assumption enters the comparison. The earlier single-placement reference is `work/orb-phase2-29/review/PrimeOrbMinimum29.lean`.

## Minimum size

`Screens N k j` says that if **one fixed pair** passes every placement on N sites, its sum is at most k. In `PrimeOrbJointMinimum29.lean`, `least` proves the following table. Take the first applicable row.

| Condition | Smallest N |
| --- | --- |
| 2k < j+6 | 4 |
| k even and j+6 = 2k | 4k−8 |
| k < j+3+((k−1) mod 2) | 4k−7 |
| Otherwise | 4k−6 |

For example, k=4 and j=2 give N=8. Take cyclic gaps (1,1,4,2) and (1,1,2,4). Their inequalities are 23u+19v ≤ 106 and 19u+23v ≤ 106. A pair of sum 5 would have a coordinate at least 3, which puts one cost at 107 or higher. The single-placement minimum is 10 by `even_saving` and the earlier `Minimum.least`. At the full drop j=2k the original square still suffices.

## Fixed size

In `PrimeOrbJoint29.lean`, `formula` tests any N≥4, k≥1. Write k=2r+e+1 with e∈{0,1}. Choose positive x≥y with x+y=N−2 using `left` and `right`. At odd N the difference is one. At even N≥6 it is 2e. At N=4 take x=y=1. Screening holds exactly when

\[
2((r+e)y+rx)<(x+1)(y+1)+j.
\]

`two` uses the two orders (1,1,x,y) and (1,1,y,x). If the inequality fails, `evades` gives the same illegal pair (r+e+1,r+1) passing every placement at that size. For j≤2k, `joint_list` preserves an arbitrary predicate on a candidate and tests every row of its dependent list at both placements.

The energy criterion alone does not construct a legal failed-test witness with the prescribed other properties. A different list per placement changes the quantifier order. These results concern the local patch comparison, with no new conclusion about the price theorem.

## Arbitrary families and adaptive widths

`PrimeOrbJointFamily29.lean` allows any index type and any number of sites and drop target for each index. In `two_of_family`, when the whole family forces a fixed pair into the width budget, two members of the family already suffice. They can coincide. On the boundary u+v=k+1 each failed test removes an initial or final interval of integer u. The proof selects the first point hit by a final interval and uses a second test covering its predecessor.

In `adaptive_axes`, if each placement admits some illegal pair, each admits either (k+1,0) or (0,k+1). This yields a two-element menu for the bare width problem. The proof gives no additional candidate predicate for these two axis pairs.

## Evidence

The base input is the loaded `PrimeOrbMinimum29` revision recorded in `MinimumPin.json`. Its library also contains `PrimeOrbPatchGap29`. The first new file imports `PrimeOrbMinimum29` and `Mathlib.Tactic.Linarith`. Further files import `PrimeOrbJoint29` using the exact checked object in `JointInputs.json`. The guarded runner is `L37/Check-SharedLean.ps1` with Lean 4.37.0 and ordered project libraries. The individual checks and their axiom reports are distinct from a full dependency audit or independent replay.

Successful logs are `PrimeOrbJoint29-2.log`, `PrimeOrbJointMinimum29-2.log`, and `PrimeOrbJointFamily29-1.log`. The first attempts for the first two modules were unsuccessful and are retained as diagnostics. `Receipts.json` records the matched source and output hashes.
