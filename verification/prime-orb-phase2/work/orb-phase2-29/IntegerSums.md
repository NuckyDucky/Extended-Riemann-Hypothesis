# A sum of nearby integer arrays

Here is a direct alternative to the single modular fit. It works for arbitrary integer columns and gives a second way to use nonlinear equations. The fixed-list decomposition and both cofinal equivalences below passed Lean 4.37. See [Walk](PrimeOrbWalk29.lean), [Near](PrimeOrbNear29.lean), [Walk check](../../reports/orb-phase2-29/PrimeOrbWalk29-2.log) and [Near check](../../reports/orb-phase2-29/PrimeOrbNear29-2.log). The polynomial argument remains a written proof.

## Fixed list

Let \(W_j\in\mathbb Z^I\) for a finite list \(j\in J\), \(X\in\mathbb Z^I\), \(\|X\|_\infty\le1\). Fix integers \(m\ge1\), \(4^p>|I|\). Let
\[
 \mathcal Y_m=\left\{Y\in\mathbb Z^I:\quad
   \left\|Y-\sum_j c_jW_j\right\|_\infty\le 3/m
       \text{ for some real } |c_j|\le1 \right\}.
\]
A separator of height \(H\) is an integral \(f\) of sup norm at most \(H\) orthogonal to the list with \(f\cdot X\ne0\).

**If there is no separator of height \((2p+1)m\), then \(X\) is a sum of exactly \(m\) members of \(\mathcal Y_m\)**, allowing repetitions. The corresponding coefficients sum to zero at every column. Moreover the partial sums can be chosen so that
\[
 Z_0=0,\quad Z_m=X,\quad
 \left\|hX/m-Z_h-\sum_j a_{hj}W_j\right\|_\infty\le1/m,\qquad
 0\le a_{hj}<1,\quad a_0=a_m=0. \tag{1}
\]
This also works with error \((2+\|X\|_\infty)/m\) for increments at any target height.

Proof. For \(0<h<m\), apply [Grid.of_exact and Grid.ready](PrimeOrbGrid29.lean) with \(Q=m\), target \(hX\) and \(D\) large enough that
\(mD>(2p+1)m\max_j\sum_i|W_{ji}|\).
A short exact relation on the list annihilates \(X\), so annihilates \(hX\). The repeated Fejér selection [Kernel.choose](../orb-publication28/ChooseProbe.lean) makes all the angles
\(hX_i/m-\sum_j c_j W_{ji}/(mD)\)
within \(1/m\) of integers simultaneously, with \(0\le c_j<mD\). This proves (1) using a common denominator for all \(h\). At the endpoints take the indicated trivial data. Subtract consecutive equations, put \(Y_h=Z_h-Z_{h-1}\), and take \(c_{hj}=a_{h-1,j}-a_{hj}\). The errors and coefficients telescope.

Conversely, if \(X\) belongs even to the **real span** of \(\mathcal Y_m\), then every integral annihilator \(f\) with \(3\|f\|_1<m\) kills \(X\). Indeed \(f\cdot Y\) is an integer of absolute value strictly below one for every such \(Y\).

Thus the following conditions on the signed square, with \(n=2^w\), are equivalent at the level of fixed constants and cofinal widths.

1. Separation.
2. For some fixed \(A,D\in\mathbb N\), \(D>0\), cofinally in \(w\), for every signed legal list of size at most \(2^{\lfloor w/D\rfloor}\), \(X\) is outside the real span of \(\mathcal Y_{n^A}\).
3. The same with nonmembership in the integer span, or impossibility of the indicated \(m\)-term sum, or impossibility of (1).

Indeed (1 in this list) with exponent \(C\) gives the second with \(A=C+5\) for \(n>3\), by \(|I|=n^4\). Any version of the third gives Separation with \(C=A+1\) for \(w\ge5\) since \(p=2w+1\) works and \(4w+3\le n\). The divisor \(D\) and good widths are retained, discarding only the specified initial widths. This makes the scalar quantifiers explicit. Each member of the nearby set can use its own real coefficients but **all** members use the same list.

### What was checked

The verified theorem `outside_iff` even removes the bound on the coefficients defining the generating set. The integer vectors themselves still have to be within \(3/m\) of the **one fixed real span**. The proof uses no coefficient bound in the implication from a separator. The reverse implication uses the stronger decomposition with bounded coefficients. `no_walk_iff` uses the bounded coefficient increments and their exact sum. Both quantified theorems preserve \(D\). The additional partial-sum control is supplied separately by `chain`. All nine reported declarations use only the standard three axioms. This verifies the changes of target. A uniform construction establishing one of them is still needed.

## Polynomial criterion with no bound on degree

Write \(U=\mathop{\mathrm{span}}\nolimits_{\mathbb R}\{W_j\}\), \(M=|I|\ge1\), \(S=\max_i\sum_j|W_{ji}|\). Let \(P\) be an integer polynomial of total degree \(d\ge1\) in the entries, coefficient absolute sum \(L\), \(P(X)\ne0\). Say it has order at least \(k\) along \(U\), \(1\le k\le d\), if every coefficient of \(z^i\) for \(i<k\) in \(P(u+zv)\) vanishes for every \(u\in U\) and \(v\in\mathbb R^I\). Equivalently the same holds over \(\mathbb Q\), or as a formal polynomial in coordinates on \(U\) and the ambient space.

There is a separator of height \((2p+1)m\) whenever
\[
 \boxed{\qquad L\big(M(S+1)\big)^d(3/m)^k<1,\qquad m\ge3.\qquad} \tag{2}
\]
The argument actually puts the entire span of \(\mathcal Y_m\) in the zero set of \(P\) under (2).

Choose a basis \(Y_1,\ldots,Y_s\) of this span among its integer generators. If \(s=0\) use \(P(0)=0\). Write \(Y_i=A_i+E_i\) with \(A_i\in U\), \(\|A_i\|_\infty\le S,\|E_i\|_\infty\le 3/m\). Expand
\[
 P\!\left(\sum_i t_i(A_i+zE_i)\right).
\]
Only powers of \(z\) at least \(k\) occur. For the coefficient absolute sum of each coordinate linear form in \(t\), the two bounds are \(sS\) and \(3s/m\). By submultiplicativity and the binomial theorem, each input monomial of degree \(b\le d\), restricted to powers at least \(k\), contributes at most
\[
  s^b\sum_{j=k}^b{b\choose j}S^{b-j}(3/m)^j
    \le (s(S+1))^d(3/m)^k
\]
per unit of input coefficient. At \(z=1\) the polynomial has **integer coefficients**. Their absolute sum is strictly below one by (2) and \(s\le M\), proving the assertion. In particular \(X\) cannot lie in the span. There is no evaluation on a large interpolation grid, no factorial and no need to choose a modulus avoiding \(P(X)\).

For the square take \(D\ge1\), \(r\le2^{\lfloor w/D\rfloor}\), hence \(S\le n^3\) and \(M=n^4\). If \(L\le n^{Bd}\), \(k\ge\delta d\), \(B\ge0\), \(0<\delta\le1\) fixed, it suffices to take
\[
 A=1+\left\lceil(B+8)/\delta\right\rceil,\qquad C=A+1.
\]

Indeed \(2\le n\) gives \(M(S+1)\le n^8\) and \(3<n\) yields \(3/n^A<n^{1-A}\). These constants are deliberately simple. The certificate polynomial may depend on the list, the width and the target. The special case \(P(Z)=f\cdot Z\) gives the converse from a separator with \(B=C+4,\delta=1\). Thus **high relative order and bounded coefficient growth** are another equivalent target. They permit nonlinear constructions while retaining the original exponential list size.

## A sufficient condition on larger sums

Let \(\mathcal C\) consist of legal signed columns, including all coordinate indicators at \(u=v=0\). Let \(P\) vanish on sums of at most \(R\) arbitrary scalar multiples of these columns. At a point of the span of any fixed list of size \(r\le R\), the polynomial vanishes after adding an arbitrary perturbation supported on at most \(R-r\) coordinates. Every monomial in the perturbation variables of degree at most \(R-r\) appears already in one of these restrictions. Hence \(k=R-r+1\) works. In fact each nonzero homogeneous perturbation component at the point is itself an equation on sums of at most \(R-r\) columns. This can improve the order if their least equation degree is known.

For instance, a common integer equation of degree at most \(K R\), absolute coefficient sum at most \(n^{Bd}\), nonzero at \(X\) for \(R\ge2r\), would suffice with \(\delta=1/(2K)\). The conclusion also applies to equations on all real networks of those shapes. Single equations for sums must have degree greater than \(R\) by the coordinate restriction argument at zero. The existence of the required common equation, or of the more general list-specific certificates at exponential \(r\), remains a separate task.
