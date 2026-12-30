# A signed cylinder mark from three samples

Private research note · 29 December 2026 UTC · Illustrated note

## The passage worth reading

Adrian Diaconu's [preprint](https://hexagonmath.org/2612.10210v1) discusses
Nick Scott's [Signed Frobenius correlations on the prime cylinder](https://hexagonmath.org/2612.05305v1)
in three places. Page numbers below refer to the v1 PDFs.

* [§1.3.3, p. 12](https://hexagonmath.org/pdf/2612.10210v1#page=12)
  identifies the outstanding signed comparison with a piece of Scott's
  exact formula.
* [§9.3.2, p. 54](https://hexagonmath.org/pdf/2612.10210v1#page=54)
  identifies the same first-prime coefficient in the quadratic example
  for \(\mathbb Q(\sqrt 2)\). It is \(1+\chi_8(p)\) for odd primes.
  The locations with weight two also supply the downward bends.
  [Scott, p. 51](https://hexagonmath.org/pdf/2612.05305v1#page=51)
  instead uses four moments, with the corrected expression
  \(ac-b^2-(b+ta)^2\). The shared coefficient does not identify the two tests.
* [§11.2.2, p. 64](https://hexagonmath.org/pdf/2612.10210v1#page=64)
  specializes [Scott's Theorem 11.1, p. 43](https://hexagonmath.org/pdf/2612.05305v1#page=43)
  to two intervals on different components in a quadratic field.
  Diaconu doubles (72). The coefficient \(1/2\) on Scott's zero sum
  disappears. With \(t=\log X\) and \(E=E_{D,-}(t)\), the comparison gives
  \[
  \mathcal Z=C_{D,+}(0)+C_{D,-}(t)
       =\tfrac12(\|E^+\|^2-\|E^-\|^2).
  \]
  Each diagonal term occurs twice, and reflection pairs the mixed terms.
  The order of the group is two. The nontrivial character reverses the
  mixed sign. The mixed conductor contribution vanishes at this separation.
  The omitted primes and the real-place correction still have to be counted.
  In an imaginary quadratic field conjugation exchanges the two components.
  This is why the real quadratic correction cannot simply be copied to
  discriminant −23. The specialization uses entireness in this quadratic
  case. Positivity does not follow from the identity alone.

The paper makes a substantive comparison. This does not establish that its
independent derivation requires Scott's theorem. Our follow-on uses the
interpolation idea on [pp. 52–54](https://hexagonmath.org/pdf/2612.10210v1#page=53)
and the cylinder's actual compact overlap.

## An area formula for arbitrary signed tents

For \(0<r<1,\ p_i>0\), finite real weights of either sign, put
\[
 T_r(z)=\max(0,\min(z-r,1-rz)),\qquad F(X)=\sum_i a_i T_r(X/p_i).
\]
This is the imported [TurnPulse.tent](../../../liu-cylinder/research/hankel/TurnTent.lean).
[Knot.tilted](PrimeOrbKnotTransfer29.lean) specializes the existing pulse
identity with \(r=e^{-\beta}\) and \(v=\log(X/p_i)\), keeping \(e^{v/2}\).
It concerns the compact tent itself. Any use of a different reflected
or normalized reading needs its own conversion.

At each location add all the slope jumps before deciding its sign.

| Location | Jump from the term with weight \(a_i\) |
|---|---:|
| \(rp_i\) | \(a_i/p_i\) |
| \(p_i\) | \(-(1+r)a_i/p_i\) |
| \(p_i/r\) | \(ra_i/p_i\) |

Let \(J_b\) be the resulting total at \(b\). For \(u\le x\le v\), put the
displacements of the graph along the quaternion \(\mathbf j,\mathbf k\)
axes and multiply them in their walking order. Their \(\mathbf i\)
coordinate is twice the signed area of the triangle.
\[
\begin{aligned}
 D&=(v-x)F(u)+(x-u)F(v)-(v-u)F(x)\\
  &=\sum_{u<b<v}J_b(\min(x,b)-u)(v-\max(x,b)).
\end{aligned}
\]
The first equality expands the wedge. For the second, a single hinge at
\(b\) contributes the displayed product inside the interval and zero
outside. Expand each tent into three hinges, then sum by position.
This uses the unnormalized form of the earlier
[Gaussian hinge calculation](../../../../validation/alpoge-super-zeta/gaussian-prime-windows/GaussianPrimeMesh.lean).
The mixed jet of the two original strokes reads \(2D\).

If \(u<x<v\) and there is no negative interior jump, **\(D>0\) exactly
when at least one interior jump is strictly positive**. Every such
contribution is strictly positive. If all cancel, the graph is affine
across this interval. This is the content of
[area_sum and positive_iff](PrimeOrbSignedKnot29.lean).

## Decoding one prime without estimating the others

Take \(r=1/2\), use first powers of primes only and put
\[
 D(t)=\frac{F(t-1/2)+F(t+1/2)}2-F(t).
\]
This is the preceding integral at \(u=t-1/2,\ x=t,\ v=t+1/2\).
All breakpoints are on the half-integer grid. No two distinct primes
are in ratio 2 or 4. Thus among the three sites for any prime \(p\),
each one is an isolated breakpoint for that prime alone. On each of
these cells the kernel at its midpoint is \(1/4\), giving
\[
 \boxed{\quad(D(p/2),D(p),D(2p))=(2,-3,1)\frac{a_p}{8p}.\quad}
\]
[Finite recovery](PrimeOrbRecover29.lean) allows any finite prime set
containing \(p\) and arbitrary real weights. This includes \(p=2\).
The ratio is a vector formula and is valid for a zero weight. In particular
\(a_p=8pD(2p)\). The sign of \(D(p)\) is opposite to that of the
weight. A large background can tilt the graph while leaving this area
unchanged.

For the full sum at \(X>0\), use all primes \(p\le2X\). For any three
samples under consideration choose \(R\) at least their largest argument.
Use the same finite set \(p\le 2R\) at each point. Every added prime has
\(X/p\le1/2\), hence contributes zero. This argument is exact for signed
weights. It supplies the full reading without any approximation or limit.
For all three sites above one may take \(R=2p+1/2\).

The identity is sensitive to the scale of observation. Sample errors
bounded by \(\epsilon\) can move \(D\) by at most \(2\epsilon\).
The center formula reconstructs \(a_p\) with error at most
\(16p\epsilon/3\). This is the best of these three single-site bounds.
The test resolves a local mark, while an upper bound for an entire
weighted prime sum needs more information.

## Where an upper bound must be tested

For a finite signal and \(M\ge0\), [transfer](PrimeOrbKnotTransfer29.lean)
gives an equivalence. To bound \(F(X)\le\kappa X+M\sqrt X\) on a closed
interval of nonnegative arguments, it suffices to check the endpoints
and all interior points with \(J_b<0\). The reverse implication uses
restriction. The forward proof chooses adjacent test points, uses the
nonnegative area there, and applies the [square-root chord inequality](../orb-knot-cover29/PrimeOrbKnotCover29.lean).
The slope of the linear term may have either sign on a finite interval.

For first primes at width \(\log 2\), the downward sites are exactly

* \(p\) for \(a_p>0\),
* \(p/2\) and \(2p\) for \(a_p<0\).

Weights equal to zero supply no test point. This recovers the positive
case from [§9.3](https://hexagonmath.org/pdf/2612.10210v1#page=53)
and yields a signed test. At a general width, use the total jump after
coincidences. For prime powers, collisions need separate treatment.

For the full first-prime signal and \(\kappa,M\ge0\), the same threshold
question has an eventual version. If downward sites are unbounded,
choose a single left site beyond the threshold and a right site beyond
the desired argument. Freeze the prime pool at twice the right endpoint.
The finite bound applies, since every required downward site is a test.
If the sites are bounded by \(B\), every nonzero weight is at a prime
\(p\le2B\), so after \(4B\) the signal vanishes. The nonnegativity of
the envelope handles this last case. The argument assumes the estimates
at the listed sites. It supplies no arithmetic estimate for them.

## The discriminant −23 check

For \(p\ne23\) let \(a_p=(1-\#\{x\bmod p : x^3-x-1=0\})\log p\)
and set \(a_{23}=0\). See the existing arithmetic bridge
and 47 and 59 overlap proof.
At an unramified prime the root count is 3, 1 or 0. These give the
marks −2, 0, +1 respectively. The quadratic splitting test distinguishes
inert primes from split primes. Split primes can have either of the two
nonzero marks, so the quadratic information alone loses that distinction.

| Prime | Cubic roots mod \(p\) | Position \(t\) | Signed reading \(D(t)\) |
|---:|---|---:|---:|
| 47 | none | 47 | \(-3\log(47)/376\) |
| 59 | 4, 13, 42 | 59 | \(3\log(59)/236\) |
| 71 | none | 35.5 | \(\log(71)/284\) |

The [reproducible check](ResidueChecks.py) enumerates roots and represents
each prime logarithm by its own formal coordinate. It compares the
coefficients as exact rational numbers. Each of the three samples
has its own cutoff. The [93 positions](ResidueChecks.json) include all
31 primes up to 127, including the deliberately omitted coefficient at
23. The plate draws the graphs after subtracting their
chords, so the height plotted at the center is \(-D\).

This isolates the prime mark in the first-power tent. An actual
prime-power sum can have several contributions at the same location.
The local determinant, the [two-mask cylinder determinant](../orb-det-main29/README.md)
and the corrected four-moment test in Scott's Corollary 12.3 have distinct
inputs. None of the local sign calculations supplies the global moment
sign, the eventual arithmetic bound at the selected knots or a proof
of AggregateNoExcess.

## Checked scope and reuse

`Checks.json` records matched source hashes, object hashes,
ordered libraries and axiom outputs. The base is the engine's erh437
profile with Lean 4.37.0. The finite entry point is PrimeOrbRecover29.
[Area check](../../reports/orb-diaconu29/PrimeOrbSignedKnot29-2.log), [envelope and mixed jet](../../reports/orb-diaconu29/PrimeOrbKnotTransfer29-3.log)
and [three-site recovery](../../reports/orb-diaconu29/PrimeOrbRecover29-2.log) report only propext,
Classical.choice and Quot.sound. The finite files have one deprecation
notice and a tactic-style suggestion. The supplied inputs are the
[sign lemma](../orb-knot-sign29/PrimeOrbKnotSign29.lean) and the
[interval cover](../orb-knot-cover29/PrimeOrbKnotCover29.lean).
The historical Gaussian hinge proof supplies the pattern. The current
unnormalized calculation uses its own proof. These are local checks
against existing libraries. They do not certify the cited papers.

The all-prime and eventual arguments above are mathematical derivations.
[Moving cutoff and tail](PrimeOrbFullKnot29.lean),
[arithmetic application](../../drafts/orb-diaconu29/PrimeOrbPainted29.lean.txt) and
[dependency walk](../../drafts/orb-diaconu29/PrimeOrbKnotAudit29.lean.txt) are separate follow-on files.
Only the rows in Checks.json are claimed as checked in this note.


At the recorded check the moving-cutoff file had one failed draft with
a real-valued index inferred for the prime set. The corrected declaration
types the index as a natural number. Its fresh check and the separate
[arithmetic labels](../orb-knot-label29/README.md) were waiting in the
shared queue. `Join.ps1` checks the required receipts, input
order and common object hashes before combining the two import groups.
Imported proof walks refer only to TurnPulse.pulse
and the second-order jet multiplication in erh437. They found zero
missing edges and excluded sorryAx, OrbArithmetic.price_pair and
FieldTarget.RootedPrice.obstruction. No full audit is claimed here for
the follow-on files.
