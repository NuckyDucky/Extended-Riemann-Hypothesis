# Prime Orb · When the cylinder forces a quaternion area

Research notes · Lean 4.37.0 · 29 December 2026 UTC

## What the tests distinguish

Let \(N=2^w\). A legal column \(T_j\) is the integer reading of four signed
tables with internal widths \(u_j+v_j\le w\). Each face entry belongs to
\(\{-1,0,1\}\). The crossed target \(I(a,b,c,d)\) equals one when \(a=c\)
and \(b=d\), and zero otherwise. The pairing sums the product of two
functions over all \(N^4\) quadruples. A mark at cost \(C\) has integer
entries of absolute value at most \(2^{Cw}\).

**Separation.** For every \(w\ge3\), every list of at most \(w+2\) legal
columns has a cost-33 mark annihilating the list and reading the target
nontrivially. See [TwoExtra.through](PrimeOrbTwoExtra29.lean).
[TwoExtra.scans](../orb-det-scans29/PrimeOrbTwoExtraScans29.lean) uses
one common mark in the calibrated and balanced degree-four quaternion tests.

**Area.** Fix a pivot \(p\). Both marks must annihilate every column except
possibly \(T_p\). Put \(a_f=\langle f,T_p\rangle\), \(b_f=\langle f,I\rangle\).
Mark \(f\) contributes the displacement \(a_f\mathbf j+b_f\mathbf k\).
For marks \(f,g\) in order, set
\[
D=a_f b_g-a_g b_f .
\]
The ordered integral has \(\mathbf i\)-coordinate \(D\), the planimeter on
the closed triangle reads \(D/2\), and the mixed jet reads \(2D\).
Exchanging two complete scans changes the integral's \(\mathbf i\)-coordinate
by \(2D\), and the mixed jet by \(4D\). Each block may use any permutation,
held fixed when exchanging blocks. Its intrinsic area cancels. See
[normalization](../orb-det-quat29/PrimeOrbResponse29.lean) and
[exchange_det](../orb-det-quat29/PrimeOrbResponseScan29.lean).

A full separator \(g\) has \(a_g=0\), \(b_g\ne0\). Thus once a mark \(f\)
detects the pivot, \(D=a_f b_g\ne0\). Swapping the marks if necessary gives
\(D\ge1\). Conversely, a nonzero determinant requires at least one mark
which detects the pivot. [Determinant.at_height](PrimeOrbDeterminant29.lean)
proves this equivalence at any cost admitting a full separator.

## How much height is necessary

For \(w\ge3\) and exactly \(w+2\) columns, let
\[
U(w)=\max\{33,\;2w+3+\lceil\log_2(w+2)\rceil\}.
\]
At cost \(U(w)\), a positive integral exists at \(p\) **if and only if**
\(T_p\) lies outside the rational span of all the other columns.
The other columns may be dependent. If the pivot belongs to their span,
every such determinant vanishes at every cost. See
[Determinant.sharp and zero_when_redundant](PrimeOrbDeterminant29.lean).
For \(3\le w\le13\) this gives the original cost 33.

For the upper bound, select a basis among the other columns and sample
coordinates on which the enlarged matrix is invertible. Cofactors give
an integer isolating mark. A sample has absolute column sum bounded by
\((w+2)2^{2w}\) in the transposed convention of the proof. At most
\(w+1\) factors are needed. The bound
\((2w+d)(w+1)\le(2w+3+d)w\) follows from \(d=\lceil\log_2(w+2)\rceil\le w\).
The pivot mark and a cost-33 separator give the two ordered strokes.
See [visible_of_bits](../orb-det-visible29/PrimeOrbMinorVisible29.lean).

### A legal family that forces every pivot to be expensive

Index \(j\) modulo \(w+2\). Put \(P_j=((j,0),(0,0))\) and
\(A=2^{2(w-1)}\). The [cycle](../orb-det-cycle29/PrimeOrbCycle29.lean)
uses four binary faces with split \((w-1,1)\) and realizes
\[
\langle f,T_j\rangle=f(P_j)-A f(P_{j-1}).
\]
The coefficient \(A\) counts two free internal indices. A separate binary
choice leaves a single assignment for the coefficient one. The mark at
\(((1,0),(1,0))\) already separates the target with cost zero.

Omitting any \(p\) forces \(f(P_{p+n})=A^n f(P_p)\) for \(0\le n\le w+1\).
The remaining response is \((1-A^{w+2})f(P_p)\). A nonzero response
requires \(|f(P_p)|\ge1\). Taking \(f(P_p)=1\) and zero away from these
points attains the exact maximum-entry threshold \(A^{w+1}\). Thus
\(2(w-1)(w+1)\le Cw\), equivalent to \(C\ge2w\) for integer \(C\) and
\(w\ge3\). For example at \(w=17\) the mark needs \(2^{576}\), while
cost 33 allows only \(2^{561}\). The next integer cost 34 allows \(2^{578}\).

[Cycle.exact_cost, below and boundary](PrimeOrbCycleArea29.lean) give the
threshold and vanishing for all internal orders. The family is rationally
independent by [duality](../orb-det-dual29/PrimeOrbDual29.lean).
[Cycle.bracket and all_pivots](PrimeOrbCycleArea29.lean) put the least
universal cost on independent lists between \(2w\) and \(U(w)\), even
if the reader is free to choose the pivot. We have no equality assertion
for the universal cost. [Factoring the cofactor bound](../orb-det-factor29/PrimeOrbFactor29.lean)
pushes the cost-33 criterion through width **14**, since the 15 remaining
rows cost at most \(15!\,2^{420}<2^{462}\). Widths 15 and 16 lie between
this guarantee and the negative example.

[Cycle.divides, multiples and least](PrimeOrbCycleMinimum29.lean) determine
the **smallest strictly positive determinant** at every pivot and every
cost \(C\ge2w\) for this family. It is
\[
d_w=A^{w+2}-1=2^{2(w-1)(w+2)}-1.
\]
Divisibility holds even when neither mark is a full separator. In the
other direction take the diagonal unit mark scaled by \(j\) first and the
recurrence with initial value one second. This realizes \(j d_w\) whenever
\(|j|\le 2^{Cw}\). This range is sufficient and may be smaller than the
full range. At width 17 the first positive determinant is \(2^{608}-1\),
the triangle has half that area, and the scan exchange reads twice the
determinant.

## What pays for the separator

* At widths 3 through 12, [Minor.small_iff](../orb-det-patch29/PrimeOrbMinorExact29.lean)
  turns failure at cost 33 into an exact rational expansion. A separator
  of any cost rules this out. [Width 3](../orb-det-small29/PrimeOrbSmallCut29.lean)
  and [width 5](../orb-det-small29/PrimeOrbSmallFive29.lean) use two ordered
  lengths each, 2 and 7 or 2 and 25.
* At [width 4](../orb-det-four29/PrimeOrbFourWidth29.lean), lengths 3 and
  13 in both directions leave only the sorted widths \((0,1,1,3,3,4)\).
  Two simultaneous strips with \(p=q=9\) require \(60\le64\) and
  \(2016\le2016\). This pays for a cost-69 mark and hence cost 33.
* [Widths 6 through 12](PrimeOrbCutWeights29.lean) use nonnegative
  integer combinations of ordinary and reflected bounds after a split on
  the count near an endpoint. The search for weights is outside the proof.
  Lean checks the resulting inequalities.
* At [widths 13 and above](../orb-det-occ29/full1/PrimeOrbRowsJoined29.lean)
  the ordered rectangle argument uses the restricted possibilities
  for the offsets in the five-way split. See also the [edge case](../orb-det-edge29/PrimeOrbEdge29.lean).

## Tests for larger lists

[TwoExtra.next_ratio](PrimeOrbTwoExtra29.lean) applies to \(w+3\) columns
under failure at 73. For a specific family with one copy of each vertical
width \(0,\ldots,w\) plus both endpoints repeated and horizontal widths
\(w-v\), [simultaneous flags](../orb-det-occ29/padded/PrimeOrbThreeFlags29.lean)
give cost 30 from width 8 and cost 20 from width 21.
[Smaller schedules](../orb-det-occ29/short/PrimeOrbThreeShort29.lean)
give 67, 48 and 38 starting at widths 5, 6 and 7. General \(w+3\) lists
remain outside their scope.

The [matrix pencil](PrimeOrbPencil29.lean) can force a turn before
proving separation. Two short marks with controlled responses
[combine at cost 33](PrimeOrbPencilArea29.lean). For the dense example
\(T(a,b,c,d)=[a\le d+1][b\le c]\), every pencil \(\lambda T+\mu I\)
with \(\lambda\ne0\) has rank at least \(N(N-1)\). The
[staircase theorem](PrimeOrbStair29.lean) uses this when
\(17\sum_{i\ne p}4^{v_i}\le14N(N-1)\).

For positive width, suppose one injection of a \(2^k\)-element alphabet
is available and the other columns satisfy
\[
(14w+2w+k)\sum_{i\ne p}\mathrm{rows}(T_i,k)\le14w\,2^{w+k}.
\]
If cost-33 separation fails, [Pencil.obstruction](PrimeOrbPencilInteger29.lean)
forces **one nonzero integer** \(n\), \(|n|\le2^{3w+k}\), relating the
pivot and target responses of every short mark. The same integer supplies
a left eigenvalue on every funded restriction for this pivot, with
a nonzero integer vector bounded by \(2^{14w}\) killing all other matrices.
This is a necessary condition for failure.

## Reuse and limits

Use `ThroughLibraries.json` in order for
PrimeOrbTwoExtra29, `AreaLibraries.json` for
PrimeOrbCycleArea29 and the scan list
separately for PrimeOrbTwoExtraScans29. For the minimum use the
PrimeOrbCycleMinimum29 row of `Checks.json`. The factorial
proof has its own list.

Source and object checks match the local guarded receipts.
[Determinant audit](../../reports/orb-det-main29/PrimeOrbDeterminantAudit29-1.log) and
[cycle audit](../../reports/orb-det-main29/PrimeOrbCycleAudit29-1.log) walk type and value dependencies
in Lean for the listed roots. Each walk found zero missing names and
excluded 18 named suppliers, including the old price pair and rooted
obstruction. The general proofs still reach Crossing.Term.width and
CylinderTest.read_bound. The later [least determinant](../../reports/orb-det-main29/PrimeOrbCycleMinimum29-2.log)
and [factorial bound](../../reports/orb-det-factor29/PrimeOrbFactor29-6.log) have
separate checks. [Scan audit](../../reports/orb-det-scans29/PrimeOrbTwoExtraScans29-2.log)
covers the two quaternion tests. Only the standard axioms appear.
These checks use existing pinned inputs. They do not rebuild the full
import stack or establish independence from all Tensor definitions.

See [the signed tent application](../orb-diaconu29/README.md) for a
different determinant, measured on three samples of an actual graph.
