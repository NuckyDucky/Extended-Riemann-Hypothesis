# Flipping the horizontal edges

For the discriminant-\(-23\) sextic, the completed cubic class factor \(C\) can be measured at two heights \(a<b\) to count all of its zeros between them. This count uses the rectangle with vertical sides at \(-1,2\). Each outer cut must be free of zeros. When rectangles are joined, every shared horizontal reading drops out of the signed count. [Field reflection](ReflectedClassCounts.lean) · [Field and quaternion identities](FlippedEdgeBounds.lean)

## How the paint joins

At a common real coordinate \(x\), take \(A=C(x+ia), B=C(x+ib), D=C(x+ic)\). The product that reads the first band is \(A\bar B\). Its holomorphic realization along the cut is \(Q_{a,b}(z)=C(z+ia)C(z-ib)\), by conjugation symmetry. Set \(u_t(x)=\Im(C'/C)(x+it)\). On a nonzero cut the angular speed of \(Q_{a,b}\) is exactly \(u_a(x)-u_b(x)\). Pairing the two measurements before taking their positive part also gives \([u_a-u_b]_+\le [u_a-\beta]_++[\beta-u_b]_+\) for any common paint slope \(\beta\). [Lean identities](FlippedEdgeBounds.lean) · [Earlier separate-edge reading](wide_horizontal.json)

The next band's reading is \(B\bar D\). In the original order of multiplication,

\[
(A\bar B)(B\bar D)=\|B\|^2 A\bar D .
\]

This holds for arbitrary Hamilton quaternions too. The middle reading keeps its squared magnitude. Wherever \(B\ne0\), that positive real multiplier contributes zero angular motion. In the field calculation the left and right halves of each horizontal cut have equal signed contributions by reflection. Write

\[
J(t)=\frac1\pi\int_{1/2}^{2} u_t(x)\,dx .
\]

The bottom and top together contribute \(J(a)-J(b)\) turns. In a chain these differences telescope. A direct count on the outer rectangle only needs nonvanishing on its own boundary, including when an unused internal height passes through a zero. [Signed integral and shared-edge sum](FlippedEdgeBounds.lean)

Pairing before taking the positive part gives an upper bound on signed winding. On six of the original eight slices its upper bound falls below the earlier separate-edge bound. For heights \(34.125\)–\(34.25\) the bound falls from \(0.332484\) to \(0.068817\) turns, and the signed integral lies in \([-0.219429,-0.050853]\). On the most demanding slice, \(34.875\)–\(35\), both upper bounds are \(1.206951\). [Separate edges](wide_horizontal.json) · [Same-coordinate pairing](flipped_edges.json)

## Reading the vertical sides from their endpoints

Write \(C(w)\) as a constant times \((\sqrt{23}/(2\pi))^w\Gamma(w)L_\chi(w)\). Use the continuous log gamma and the canonical Euler logarithm on \(\Re w=2\). With

\[
\Theta(t)=\frac{\Im\log\Gamma(2+it)+t\log(\sqrt{23}/(2\pi))}{\pi},
\qquad E(t)=\frac{\Im\log L_\chi(2+it)}{\pi},
\]

the two vertical sides together contribute \(\Theta(b)-\Theta(a)+E(b)-E(a)\). Adding \(J(a)-J(b)\) gives the integer winding of \(C\), hence the zero count with multiplicity. This formula uses signed angular motion all the way around the original rectangle. [Completed field factor](../../validation/dottie-score/dedekind-mixed-theta/DedekindDiscriminant23CompletedProduct.lean) · [LMFDB normalization and Euler factors](https://www.lmfdb.org/L/2/23/23.22/c0/0/0) · [Implementation](flipped_edges.py)

The calculation includes the Euler denominators for \(p=2,3,5\) explicitly. For \(z=p^{-(2+it)}\) these are \(1+z+z^2,1+z+z^2,1-z^2\), respectively. Each has positive real part here. Every omitted prime has at most two local eigenvalues of modulus at most one. One endpoint and one eigenvalue cost at most \(-\log(1-p^{-2})\) in radians by the logarithmic power series. Summing over both eigenvalues and both endpoints gives a uniform allowance, in turns, of

\[
\delta_5=\frac4\pi\log\!\left(\zeta(2)\prod_{p\in\{2,3,5\}}(1-p^{-2})\right)
=\frac4\pi\log(8\pi^2/75)<0.065462.
\]

The error is independent of the heights and the number of joined bands. For any integer \(Y\ge1\), including all primes through \(Y\) makes the error at most \((4/\pi)\log(1+1/Y)\). The product over **all integers** after \(Y\) bounds the omitted prime product above and telescopes to \((Y+1)/Y\). Lean checks the one-eigenvalue estimate, the telescoping majorant under its stated term bound, and the numerical inequality for \(\delta_5\). The displayed field formula combines those estimates with the field completion, its Euler factors and the argument principle. [Lean estimates and exact hypotheses](FlippedEdgeBounds.lean) · [Field coefficients](../../validation/dottie-score/dedekind-mixed-theta/Discriminant23EulerFrobenius.lean)

## Two checks that distinguish counting from locating

* **Class factor.** Using only heights 34 and 39 gives a winding enclosure of \([5.796086,6.204370]\), including the omitted-prime allowance. Its only integer is six. A separate pass through 40 eighth-height slices finds six slices with one zero each and 34 with none. Same-height reflection puts each of the six simple zeros on the critical line. Two are above 37, at heights approximately \(37.6269965692\) and \(38.8372321564\). Polygon winding and sign brackets independently check those two intervals, and PARI checks the locations using the eta product. Conjugation brings the class-factor total to 60 through absolute height 39. This is an Arb interval result. The linked native full-sextic certificate reaches height 33. [Signed counts and control](flipped_edges.json) · [Line and polygon checks](flipped_census.json) · [Eta-product check](check_pari.py) · [Native sextic certificate](../height33-class-count/DedekindDiscriminant23SexticThirtyThree.lean)
* **Planted off-line pair.** The control polynomial has the two field reflections and roots at \(1/4\pm34.5i,3/4\pm34.5i\). On the width-\(1/8\) band centered at \(34.5\), the signed horizontal contribution is in \([1.914550,1.976337]\) turns. The logarithmic derivative on the right vertical side has magnitude at most \(2(4/7+4/5)=96/35\) by the horizontal distances to the four roots. The two vertical sides together therefore use at most \(12/(35\pi)<0.109135\) forward turns. This exhibits the same flip and a horizontal reading that detects a genuine pair. [Exact polynomial symmetries and roots](FlippedEdgeBounds.lean) · [Interval control](flipped_edges.json)

For the all-height route, fix a checked prefix. At arbitrarily high checkpoints \(T\), it suffices that the cumulative upper count above the prefix is strictly less than an independently certified lower count of line zeros there plus two. Same-height reflection would charge two for an off-line zero. This version allows crowded bands and measures the entire span from its two ends. [Lean endpoint criterion and quadratic-base transfer](FlippedEdgeBounds.lean) · [Local kernel replay](native-replay.json)

To reproduce the two-cut experiment from this directory, run the following with python-flint 0.8.0.

~~~sh
python flipped_edges.py --endpoints 34 39 --check
python flipped_edges.py --check
python flipped_census.py --check
~~~
