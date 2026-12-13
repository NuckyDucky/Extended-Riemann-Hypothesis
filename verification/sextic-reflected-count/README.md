# Using boundary motion to exclude reflected class zeros

Let \(C\) be the completed cubic class-character factor of the discriminant \(-23\) sextic. An off-line zero at \(\sigma+it\) forces a distinct zero at \(1-\sigma+it\). Their heights agree exactly. A rectangle spanning the strip \(0\leq\Re w\leq1\) and containing at most one zero therefore has all its zeros on the critical line. More generally, if it contains at least \(L\) certified line zeros, an upper count strictly below \(L+2\) suffices. Counts include multiplicity. [Lean band criterion](ReflectedClassCounts.lean)

## Measuring forward and backward turns

Traverse the rectangle counterclockwise on a boundary where \(C\) never vanishes. For real \(\beta\), paint the completed reading by \(G(w)=e^{-i\beta(w-c)}C(w)\). The exponential is entire and never vanishes. Along an edge \(w(t)\), its angular speed in radians is

\[
v(t)=\Im\!\left[\left(\frac{C'(w)}{C(w)}-i\beta\right)w'(t)\right].
\]

Integrating the positive parts of \(v\) and \(-v\), and dividing each integral by \(2\pi\), gives the forward turns \(P_\beta\) and backward turns \(B_\beta\). The argument principle gives the number of zeros inside as \(N=P_\beta-B_\beta\). Consequently \(P_\beta<L+2\) rules out every off-line zero in the band if \(L\) line zeros have been certified. The case \(L=0\) uses only the boundary. The reading measures angular travel about zero in one complex component of the paint. [Paint and slope theorems](BoundaryPhasePaint.lean) · [Lean implication from winding and a phase bound](ReflectedClassCounts.lean)

Reflection reduces the data needed at arbitrary height. With \(D=C'/C\), Lean proves \(D(1-\bar w)=-\overline{D(w)}\). The oriented vertical edges therefore make identical contributions. Set \(u_y(x)=\Im D(x+iy)\), and write \([q]_+=\max(q,0)\). On the rectangle between positive heights \(a<b\) the resulting formula is

\[
P_\beta=\frac1\pi\int_a^b[\Re D(1+it)]_+\,dt+
\frac1{2\pi}\int_0^1\big([u_a(x)-\beta]_++[\beta-u_b(x)]_+\big)\,dx.
\]

The paint leaves the vertical term unchanged. To bound the second term on an equal-width grid, take an outward-rounded upper slope from each bottom cell and a lower slope from each top cell. Pair the ascending bottom list with the descending top list. A median bracketed by every pair minimizes the resulting upper bound over constant real \(\beta\). The checker verifies the bracketing for each pair. The slope is chosen from the boundary of that particular rectangle. The fixed \(\beta=\pi/2\) comparison uses the same slope on every rectangle. [Lean minimization theorem](BoundaryPhasePaint.lean) · [Interval implementation](phase_turns.py)

Allowing a real part in the complex paint slope adds \(a\) on one vertical edge and subtracts \(a\) on its reflection. Lean proves \(2[v]_+\le[v-a]_++[v+a]_+\) for every \(v,a\). Horizontal angular speeds depend only on the imaginary part of the paint slope. Thus the purely imaginary family includes an optimal choice among **all constant complex slopes** for the paired vertical estimate and the stated finite horizontal estimate. [Vertical and horizontal minimization](BoundaryPhasePaint.lean)

## Finite experiment

Each entry is a rigorous upper bound in forward turns. The cut at height \(34.5\) was chosen by bisecting the unresolved unit interval before inspecting critical-line root locations. The bounds enclose the continuous edges, including the spaces between sample points. [Phase bounds and backward readings](phase_turns.json)

| Heights | Original | Fixed quarter-turn | Median slope |
| --- | ---: | ---: | ---: |
| 32–33 | 1.444621 | 1.194621 | 1.086738 |
| 33–34 | 1.438220 | 1.188220 | 1.050058 |
| 34–35 | 2.103918 | 2.055479 | 2.055479 |
| 34–34.5 | 1.226198 | 1.055745 | 1.011597 |
| 34.5–35 | 1.294327 | 1.323103 | 1.281007 |
| 35–36 | 1.510480 | 1.592800 | 1.501683 |
| 36–37 | 1.398065 | 1.466985 | 1.388699 |

The six rectangles obtained after the split cover heights 32 through 37. Each has \(P_\beta<2\), even with \(\beta=0\). On the whole 34–35 band, both nonzero paints remove all backward travel. Their forward interval \([1.944521,2.055479]\) contains just one integer, so exactly two turns remain. A single independent line zero would also settle the whole band by the \(L+2\) criterion.

The older polygon-winding and sign method independently checks the geometric conclusion using the same theta model. It finds four simple positive line zeros from 34 to 37, near 34.42896930, 34.94882612, 35.94754489 and 36.83211326. Conjugation adds four negative partners. Together with the prior count of 48 this gives **56 class-factor zeros through absolute height 37**, counted with multiplicity, all on the line. A separate PARI evaluation of the eta product \(\eta(\tau)\eta(23\tau)\) locates each of the four new candidates inside its certified dyadic bracket. [Winding and line brackets](census.json) · [Count through 34](../painted-disk-203/count34.json) · [Independent eta-product check](check_pari.py)

For a control, put \(z=w-(1/2+34.5i)\) and use \((z^2-1/16)((z+69i)^2-1/16)\). This puts a reflected pair at real parts \(1/4,3/4\) at each of the two signed heights \(\pm34.5\). On the positive unit band all motion is forward, exactly as it was for the painted class factor. The cut at 34.5 passes through both control zeros. Moving that cut to 34.375 leaves both in the upper band, where the checker still bounds the count consistently with two. This control distinguishes the effect of separating heights from the effect of removing backward motion. [Control polynomial and tests](phase_turns.py)

## Passage to all heights

The Lean cover theorem takes a verified prefix and a passing band around **every** remaining positive height. The band widths and the certified line counts \(L\) can vary. A second theorem accepts cumulative counts at arbitrarily high checkpoints if total class zeros minus line zeros is strictly below four. One off-line class zero would force both its same-height reflection and their conjugates, so the discrepancy would be at least four at every later checkpoint. In the full sextic count those four zeros occur at least twice because the class factor is squared. The linked quadratic-base result transfers the class-factor conclusion to this sextic. [Cover, cumulative and multiplicity theorems](ReflectedClassCounts.lean)

The general counting and reflection theorems received local kernel replay. The numerical extension to height 37 uses Arb, with an independent PARI location check. The native full-sextic height certificate currently linked here reaches 33. [Native replay receipts](native-replay.json) · [Full sextic theorem at 33](../height33-class-count/DedekindDiscriminant23SexticThirtyThree.lean)

### A width that controls both vertical edges at every height

Move the vertical edges to real parts \(-1\) and \(2\). This wider rectangle still contains the entire critical strip between its heights. The completed fold is entire. On the right edge its logarithmic derivative is

\[
D(2+it)=\log(\sqrt{23}/(2\pi))+\psi(2+it)+L'_\chi(2+it)/L_\chi(2+it).
\]

The left edge has the same oriented vertical motion by reflection. On \(\Re w\ge2\), Lean bounds the magnitude of the actual class logarithmic derivative \(L'_\chi/L_\chi\) by the sum of absolute Dirichlet terms at \(2\), uniformly in height. The project already identifies the gamma factor and the unramified and ramified coefficients. [Uniform Lean estimate](ExteriorPhaseBudget.lean) · [Field completion, including its normalization](../../validation/dottie-score/dedekind-mixed-theta/DedekindDiscriminant23CompletedProduct.lean) · [Actual prime-power expansion](../../validation/dottie-score/dedekind-mixed-theta/Discriminant23ClassLogDerivative.lean) · [LMFDB functional equation](https://www.lmfdb.org/L/2/23/23.22/c0/0/0)

A direct analytic estimate gives explicit constants. At a prime power \(p^k\), the arithmetic term's numerator has magnitude at most \(2\log p\). This follows from the at most two local eigenvalues of modulus at most one, including the degree-one ramified factor. Thus the absolute sum at \(2\) is at most \(2\sum_{n\ge2}(\log n)/n^2\le 2\sum_{n\ge2}n^{-3/2}\le4\). The last steps use \(\log n\le\sqrt n\) and integration from \(1\) to infinity. [Frobenius coefficient bound](../../validation/dottie-score/dedekind-mixed-theta/Discriminant23EulerFrobenius.lean) · [Ramified contribution](../../validation/dottie-score/dedekind-mixed-theta/Discriminant23RationalLogRegroup.lean)

For \(0\le t\le b,\ b\ge1\), put \(m=\lceil b\rceil\). The partial fractions and recurrence of the digamma function give

\[
\Re\psi(2+it)=\frac{1}{1+t^2}-\gamma+
\sum_{n\ge1}\frac{t^2}{n(n^2+t^2)}
\le 1+(1+\log m)+\frac{t^2}{2m^2}\le\frac52+\log m .
\]

The first \(m\) terms are bounded by the harmonic sum. The tail is at most \(t^2\int_m^\infty x^{-3}\,dx\). Since \(\log(\sqrt{23}/(2\pi))<0\), the positive vertical speed on the right edge is at most \(\log(b+2)+7\). Consequently the combined forward turns on both vertical edges are at most \((b-a)(\log(b+2)+7)/\pi\). [Digamma series](https://dlmf.nist.gov/5.7.E6) · [Digamma recurrence](https://dlmf.nist.gov/5.5.E2)

Choose a width satisfying

\[
 b-a\ \le\ \frac{\pi}{2(\log(b+2)+7)} .
\]

This gives both vertical edges together at most half a forward turn for every \(0\le a<b\) with \(b\ge1\). Lean checks the arithmetic uniformity and the integral implication from a pointwise speed bound. The explicit constant \(7\) uses the analytic estimates above. For instance, subdividing each \([m,m+1]\) for integer \(m\ge1\) into \(\lceil2(\log(m+3)+7)/\pi\rceil\) equal pieces satisfies the width constraint everywhere. The horizontal cuts used in a winding argument must also have certified nonvanishing. [Formal integral implication](ExteriorPhaseBudget.lean)

The remaining all-height estimate on this route concerns only the two **horizontal** edges. If at least \(L\) line zeros have been witnessed, it suffices to make their combined forward travel strictly less than \(L+3/2\) on bands covering every remaining positive height. The horizontal integrals now span \(-1\le x\le2\). A horizontal cut through a zero must be shifted.

### Testing the width rule on the two-zero band

Eight equal slices of width \(1/8\) cover heights 34–35 and satisfy the width constraint. On each horizontal boundary, Arb encloses the phase slope on 512 cells from \(x=1/2\) to \(2\). Reflection supplies the other half. The radius-\(13/8\) model covers this wider rectangle with room for the same radius-\(1/32\) Cauchy derivative estimate, since \(\sqrt{(3/2)^2+(1/2)^2}+1/32<13/8\). The Taylor degree is 128 and the sampling radius is 2. The line locations were already known when this wider test was run. Its grid is equally spaced and the computation only reads boundary values. [Wide-boundary computation](wide_horizontal.py) · [Exact upper bounds in millionths of a turn](wide_horizontal.json)

All eight slices pass. Six have total forward bounds below **one** turn, proving the entire class rectangle has zero zeros there. Only two slices can contain a zero. Their upper bounds are \(1.399489\) on \([34.375,34.5]\) and \(1.629146\) on \([34.875,35]\). Each can hold at most one zero counted with multiplicity. The full-band winding is two, which puts one simple line zero in each of those two slices even without a critical-line search. The largest horizontal upper bound was \(1.206951\) turns. The largest vertical upper bound was \(0.422196\) turns. [Wide certificates](wide_horizontal.json) · [Two-turn winding](census.json)

### Flipping and joining bands

The signed readout at the top of one band cancels its copy at the bottom of the next. Across 40 consecutive slices, two outer horizontal cuts suffice to count six zeros between heights 34 and 39. The two vertical sides have an endpoint Euler error below 0.065462 turns for any span when the primes 2, 3 and 5 are retained. The same calculation detects a planted off-line pair in a control. [Derivation, quaternion identity and reproducible checks](flipped-edges.md)

## Reproducing the checks

From this directory run the following with Python, python-flint 0.8.0, and PARI/GP for the last command.

~~~sh
python phase_turns.py --check
python census.py --check
python wide_horizontal.py --check
python check_pari.py
~~~

The phase calculation uses the degree-56 theta model on the disk of radius \(3/4\) around the unit-band center. Every contour cell lies at radius at most \(\sqrt{1/2}\) and has a surrounding disk of radius \(1/32\) within the theta model. If \(E\) bounds the analytic value error on that model, Cauchy's formula bounds the derivative error on the contour by \(32E\). Interval division requires a strictly nonzero value enclosure on every cell. Each edge is divided into 1,024 equal cells. [Theta model and error](../painted-disk-203/count32.py) · [Directed phase integrals](phase_turns.py)

For the native proofs, use Lean 4.35.0 with the compiled imports of the sextic project on \(\texttt{LEAN_PATH}\), including \(\texttt{Gauss23StripReflection}\) and \(\texttt{DirectAbelianScope}\). Run the command below with a fresh output directory. The replay script builds each module with warnings as errors, audits the printed public declarations and passes the exact compiled object path to the independent kernel checker. [Native replay script](replay.py) · [Axiom checker](../ordered-mass-cylinder/verify_axioms.py) · [Kernel checker](../stable-prime-horn-all-ranks/ReplayOne.lean)

~~~sh
python replay.py --out /path/to/replay-output
~~~
