# Prime Orb · The triangular cut and the first remaining width

Private Phase II handoff · Lean 4.37.0 · 29 December 2026 UTC

## Result

Let N = 2^w. Each of the r legal columns T_j is a four-face contraction with
internal widths u_j + v_j ≤ w. Binary means the signed integers −1, 0, 1.
Write I(a,b,c,d) = [a=c][b=d]. A separator is one integer marking f with
|f(x)| ≤ 2^(Cw), zero pairing with every T_j, and nonzero pairing with I.
The pairing sums f(x)g(x) over all four external labels.

| Width | Family | Lean conclusion |
|---|---|---|
| w ≥ 3 | r ≤ w+1, all legal signed lists | C = 33 by [up_to_next](PrimeOrbTriangle29.lean#L200) |
| w = 2 | r = 3 | C = 45 by [at_two](PrimeOrbTriangle29.lean#L195). Shorter lists already have C = 33. |
| w = 1 | two explicit legal columns | No C works for this list by [Unit.witness](PrimeOrbUnit29.lean#L59). |

The earlier [Rectangle.up_to_width](../orb-phase2-29/PrimeOrbLinear29.lean#L38)
handles r ≤ w. At w = 1 the identity is the swap plus the product of the
alternating two-forms (b−a)(d−c) on labels 0 and 1. The two terms have
widths (0,1) and (1,0). This also explains why one exact column and two
columns with exact sum are different questions. No optimality of 33 or 45
is asserted.

## Why the extra column fits

The scale argument has an exceptional endpoint at r = w+1. The [occupancy
dichotomy](../orb-support-occ29/PrimeOrbFull29.lean#L115) either recovers
the older good even scale or supplies p with v_p = w and
3 ∑_j 4^(v_j) ≤ 4·4^w. In the latter case u_p = 0. All the other columns
together cost at most N²/3 equations. The conventional cut would charge N²
more for p.

Reflection now gives T_p(a,b,c,d) = A(a,d)B(b,c). We charge the equations

    ∑_a F(a,b) A(a,d) = 0    for d ≤ b.

These cost N(N+1)/2. For the other columns use their ordinary top equations
for every right input. The integer box lemma gives a nonzero F. Choose d
*afterwards*, as the first b with a nonzero entry, and choose c with F(c,d) ≠ 0.
In the pairing at right input (c,d), every b < d vanishes by the choice of d.
Every b ≥ d vanishes by a charged equation. The target returns F(c,d).
This is [first](PrimeOrbTriangle29.lean#L56) followed by
[triangular](PrimeOrbTriangle29.lean#L97). No inverse of A or B is needed.

The equation fraction is at most 5/6 + 1/(2N), which is at most 43/48 for
N ≥ 8. The height-33 argument allows 33/36. At N = 4 the integral count is
at most 5 + 10 = 15 out of 16, exactly the allowance 45/48. Prime Orb's
[Ordered](../orb-phase2-29/PrimeOrbOrdered29.lean) uses the opposite order
and develops a more general rectangle construction. The present proof uses
the endpoint factorization, with the occupancy dichotomy supplying the case split.

## What a failure would have to look like

Pick **any** set L with 24 ∑_{j∈L} 2^(u_j+v_j) ≤ 2^w. Call its rational span V.
Map every full column to its class in the quotient by V. If the dimension of
the span of these classes is ≤ w+1, [mod_light](PrimeOrbTriangleRank29.lean#L69)
gives one separator with C = 69, without any bound on the number of columns.
The proof selects actual columns representing a basis and uses
[with_light](PrimeOrbTriangleSlack29.lean#L18) on those representatives and L.
The linear argument restores vanishing on the other columns. The marking
never gets multiplied by a rational denominator.

In the usual range r ≤ 2^⌊w/D⌋ one may put every column with
u_j + v_j + ⌊w/D⌋ + 4 < w into L. Thus [tests_iff](PrimeOrbTriangleRank29.lean#L110)
allows testing just the residual dimension ≥ w+2 case for w ≥ 3 and C ≥ 69.
If the test proposition fails at those parameters, [core](PrimeOrbTriangleCore29.lean#L41)
chooses a least-size failing list. It is expensive at every ordinary cut.
Every affordable L leaves dimension at least w+2. For every j, a bounded
integer detector kills all the other columns while reading both j and I
nontrivially. The detector can vary with j.

## A concrete test for the next column

At exactly r = w+2, w ≥ 3, fix j. Write a(f) = ⟨f,T_j⟩ and b(f) = ⟨f,I⟩.
Deleting j already gives a marking f at height 2^(33w) which kills the
other columns and has b(f) ≠ 0. If a(f) = 0, it also works on the full list.
Otherwise try a second marking g, with the same height and vanishing
conditions, using a different order or cut.

    a(f) b(g) − a(g) b(f) ≠ 0  ⇒  a(f) g − a(g) f separates the whole list.

Each coefficient has magnitude at most 2^(39w), from 2^(4w) inputs,
marking height 2^(33w), and column bound 2^(2w). The combined height is
at most 2^(72w+1) ≤ 2^(73w). The [rigidity theorem](PrimeOrbTriangleCore29.lean#L85)
proves the determinant must vanish on failure, even for zero readings.
[forced_ratio](PrimeOrbTriangleCore29.lean#L115) supplies an f with both
readings nonzero for each j if the full list fails at C = 73.

**The next question** is whether a second order or a restricted rectangle
can force a different ratio for some j. The checked argument does not
produce that mismatch. A genuine exact expansion of the target would
force the same ratio. In an ordered scan that multiplies all pairings by
one common nonzero scalar, the determinant scales by its square. That
observation is an interpretation, outside these Lean modules.

## Other results from the same matrix priority

* [Signed column charges and rounding](../orb-support-column29/README.md).
  For w ≥ 2 a full-width signed example has charge 2^(4w+2) in one
  orientation and 2^(6w) in the other. Independent precisions can be used
  in the same simultaneous rounding. The rounding theorem assumes failure
  of the specified separator and an explicit bound on each charge. The
  example certifies no universal discount.
* [Joint placement tests](../orb-support-patch29/README.md).
  If a family of placements forces the width bound on one common pair,
  two members suffice. For k=4 and required drop j=2, two placements work
  on eight sites, while one placement requires ten. Changing widths with
  each placement changes the problem. No common candidate is constructed.

## Reuse and verification

The base pin is the loaded orb-phase2-29 revision
8e0ce7bf6ea939dd3f882b3a76ac2bdabb012415a3bef766b5b72a72745e373f.
Use `Checks.json` for exact source, object, receipt, input order,
logs and axiom reports for all twelve proof files plus the audit consumer.
`Verify.ps1` repeats the local digest and log checks without
starting Lean. Two grid receipts were repeated with the checked input
directories because intermediate catalogue libraries were unregistered.
The direct checks reproduced both original object hashes.

For a new consumer of the triangular results, use the ordered
main_consumer_libs from Checks.json with L37/Check-SharedLean.ps1.
Import PrimeOrbTriangleCore29 and, for the exceptional example,
PrimeOrbUnit29. For source integration the order is PrimeOrbFull29 from
the [occupancy folder](../orb-support-occ29/PrimeOrbFull29.lean), then
PrimeOrbTriangle29, PrimeOrbTriangleSlack29, PrimeOrbTriangleRank29 and
PrimeOrbTriangleCore29. PrimeOrbUnit29 is separate. Keep the column and
polygon projects in their own import groups.

The [audit consumer](PrimeOrbSupportAudit29.lean) reads the kernel environment
for each of six roots. The [successful log](../../reports/orb-support-triangle29/PrimeOrbSupportAudit29-1.log)
reports zero missing names, all 16 exclusions and each required path.
The roots reach 8,035 / 8,043 / 5,410 / 16,929 / 16,948 / 8,751 declarations
respectively, counting the root. They exclude the specified price,
obstruction and slot suppliers. The positive separation routes still
reach Term.width, and forced_ratio uses CylinderTest.read_bound.
This is evidence for these imports. It does not replace the public
combined replay. [OccupancyAudit.json](OccupancyAudit.json) and
`OccupancyComparison.json` record the separate
matrix audit and comparison. The private matrix project is orb-support29.
Only the logs named in Checks.json are the successful checks for this handoff.



## Matrix handoff

All twelve proof modules have loaded review entries in the private
`orb-support29` project. `Matrix.json` records the exact
items and revisions. `Matrix.ps1` compares the recorded theorem
sources with current entries. Search from the engine folder with
`./research.ps1 share find "Prime Orb" --limit 30`. These are open reviews.
No naming decision, public push, or change of the HIGH priority is implied.

The separate full matrix walks for [the failure core](CoreAudit.json),
[the ratio](RatioAudit.json), [dyadic precision](GridAudit.json) and
[the two-placement principle](JointAudit.json) completed with zero missing
names. The core and ratio walks reached 16,947 and 8,750 other names.
Adding the root recovers the corresponding in-environment counts above.
The [occupancy](OccupancyAudit.json) walk reached 4,476 other names. Each
walk checks its own exclusions and imports. The passing check reports in
Checks.json cover 42 distinct declarations.
