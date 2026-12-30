# Independent review of the phase, grid and rectangle arguments

I read the sources and receipts without compiling. The local source and
object hashes matched in all 15 modules checked, including the six rectangle
modules, Cofinal, Packing through Grids and Barrier through Fixed. Each
direct project import resolved uniquely in its recorded library order.

## One fixed phase

[Fixed](../schedules/alternate/Fixed.lean) fixes a run cofinally before
the separator parameters. It leaves the winning run unidentified. The
pointwise contradiction still checks both compression requests. The
three terminal width indices from \(t+1+12d\) are 197, 989 and 10098.
They fit 200, 999 and 10100 respectively. Enlarging the first compression
from 899 to 900 keeps the separate quarter bound. The initial
\(B(1)\) pays the factor two in \(2^m\le2a^d\). The first inaccessible
level requires existence at every earlier index, with no need for
compatible choices of witnesses.

The failed descriptor has \(V+12as<4aV\), hence \(V>3s\).
[Cuts](../schedules/alternate/Cuts.lean) first applies signed dissociation
to actual independent columns, then extends the row identities over
\(\mathbb Q\). The masks cover all input tuples. The support argument
counts distinct incident vertices on **each** side. The vertex sets may
overlap. The disjoint leg sets give \(s\ge1330\), then \(V\ge3991\).
The recurring cut is a fixed suffix index with fixed arity and vertex
count. The maps and tables can vary.

I independently traversed the archived Fixed and Grids graphs, checked
their workflow, source, object and graph digests, and reproduced both
[price](../schedules/alternate/Delta-price.tsv) and
[failure](../schedules/alternate/Delta-failure.tsv) differences exactly.
Counts include each root. The reference sets are the supplied 3,849
published slot names and 55 outside Epics.

| Root | Total | Local Tensor owners | Slots | Outside |
|---|---:|---:|---:|---:|
| Conditional price | 92,556 | 4,257 | 2,946 | 42 |
| Grids price | 93,641 | 5,130 | 3,849 | 55 |
| Fixed price | 93,556 | 5,118 | 3,833 | 55 |
| Fixed failure | 26,471 | 3,852 | 3,833 | 55 |
| Fixed rank witness | 28,302 | 3,989 | 3,830 | 55 |

Fixed price loses 186 names and adds 101 overall. Within Tensor it loses
16 and adds four. The old catalog, alternatives and budget lemmas leave.
The width equation and scale existence with two auxiliaries enter.
The proof still reaches Slots.pointwise, Host, HasSeparator, reset,
the panel and lift steps, failed_patch_by_energy and Patch.signed_family.
It avoids both Flex.Path.compress and advance. Fixed imports Cuts, yet
signed_rank and constants are outside the price closure. Even conditional
price reaches Separator.scheme through another route while avoiding
HasSeparator.assemblyStep. The two price walks have no missing owners
or declarations and report the three standard axioms. These are loaded
environments without an independent joined replay.

**Written improvement.** Take
\(k=665w+\lfloor w/3\rfloor\) in the signed decoder. Then
\(3k+4w\le2000w\) and eventually
\((2K+666)w+2\le2^{\lfloor w/3\rfloor}\). Thus the same argument forces
rank above \(2^{665w}\), at least 666 incident vertices per side,
\(s\ge1332\) and \(V\ge3997\). The cut and constants recur by the
same finite choice. This strengthens the witness independently of price.

## Grids

[Grids](../schedules/Grids.lean) gives the same \(C,D\) for a fixed
\(d\). The threshold may depend on \(A,n\). The finite band count and
\(d=241\) example check out. Density counts exponents, with the
global iteration a written consequence.

**Written improvement.** For each \(a\) separately, sort the bad base
exponents and take every \(h_a=\lceil(n+12)/a\rceil\)-th. If \(k,k'\)
are consecutive samples, \(ak'\ge ak+n+12\). For large \(k\), the
upper endpoint \(2^{ak+n}J/2\) is integral, so the actual recentered
widths \(\lceil tJ/2\rceil\) grow by at least 4096. The same endpoint
containment applies. Packing at \(aR\) gives at most
\(h_a(2aR+g)\) bad base exponents. It suffices that
\(2\sum_a a h_a<d\). For \(A=\{1,2,3\}, n=7\), this permits \(d=121\).

## Rectangle occupancies

[Occupancy](../PrimeOrbOccupancy29.lean) uses a last maximizer so the
right inequality is strict. Its discrete second difference gives the
integer deficit one at every radius. The recurrence yields the stated
\(11/12\) bound, hence exponents 33 and 69 in [Linear](../PrimeOrbLinear29.lean)
and [Slack](../PrimeOrbSlack29.lean). [Scales](../PrimeOrbScales29.lean)
counts both endpoints separately in the weighted total. One saturated
term at each of the \(w+1\) positions already costs at least the entire
budget at every scale. This limits the strict rectangle criterion.
The reviewed sources still use Term.width and CylinderShop.flip.
I verified their receipts only, without a complete rectangle graph walk.

**Written improvement to 22, 47 and 37.** Let \(i\) be that same
maximizer, \(q=\min(i,w-i)\), \(d_j=|i-v_j|\), \(k=|2i-w|\).
Keep the per-equation costs in [Box.box](../PrimeOrbBox29.lean).
For binary faces and \(2i\ge w\), across equations cost
\(p=w+k+u_j\) bits in the absolute row sum. Along equations cost
\(p=w+v_j\) since only one second coordinate survives. For \(2i<w\)
swap \(u,v\). In either orientation \(p\le2w-q+d_j\) by legality.
The ratio of equations to variables is at most \(4^{-d_j}\).
With \(H=2^{Cw}\), each equation contributes
\(H2^p+1<(H+1)2^p\), so it suffices to bound the sum of normalized
costs \((Cw+p)4^{-d_j}\) by \(Cw\). Zero equations are immediate.

For \(A=24w-q\), the kernel \(K(d)=(A+d)4^{-d}\) is exactly
\(\sum_{h\ge1} b_h(h-d)_+\), with
\(b_h=[9(A+h)-15]4^{-h-1}>0\) by second differences and decay.
The tent bounds \(h^2-1\) are attained by the comparison counts
three at distance one and two at each greater distance. Hence
\[
 \sum_j K(d_j)\le (11/12)A+41/36.
\]
This is below \(22w\) for \(q\ge2\). For \(q=0,1\), the tent at
\(h=q+2\) has a further deficit of at least one. In units of half the
score, the left endpoint extension gives \(S(-2)=-1\) and the right
extension gives \(S(w+2)\le S(w)-3\). Combine the applicable endpoint
with the ordinary bound on the opposite side, strict on the right.
Subtracting \(b_{q+2}=(216w+3)4^{-q-3}\) suffices in both cases.
This proves \(C=22\) in writing. For the extra columns, increasing
\(C\) leaves at least \((C-22)w/12\) available, and they cost at most
\((C+3)w\sum_{j\notin S}2^{u_j+v_j-w}\). The factor 24 condition
gives \(C=47\). Outside near, five unused bits beyond the length
exponent give factor 32, hence \(C=37\). I also checked the weighted
bound on all sorted saturated profiles of length \(w\) for \(1\le w\le9\).
The three improvements in this review have no new Lean check.
