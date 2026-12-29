# Positive mixtures can use adaptive visits. Signed mixtures can hide the profile.

These are written deductions in the [aggregate model](HelixSums.md). Assume \(d>K=\Omega(N)\), positive half-height \(N\), and at most \(r\ge1\) constituent traces. One measurement is the weighted sum at a single location. Counting exact observations allows large integer offsets and unrestricted computation. The objective is the whole aggregate as a function.

| Input | Number of observations | Scope |
|---|---:|---|
| Nonnegative real weights | \(\le 2r+1+r(2^K-1)\) | Adaptive, independent of \(d\) |
| At most \(r\) unweighted copies | \(\le1+r(2^K-1)\) | Adaptive |
| Arbitrary real weights | \(O(2^L r(1+K\log(d+1)))\) | Fixed schedule |
| Two signed copies at \(N=6\) | \(\ge\lceil\log_2 d\rceil\) | Even adaptive |

For \(N=6\) the positive real bound is \(5r+1\). In the same setting a fixed schedule for even one positive trace requires \(d\le\binom m{\lfloor m/2\rfloor}\) by [capacity_twelve](../../../../liu-cylinder/research/hankel/HelixVisitCapacity.lean#L27). These are query bounds. No stable inversion from inexact sparse measurements is asserted.

## Reading the mass first

Write \(3F=A+C\) for the mass and periodic sums. Each of at most \(H=(d+1)^K\) possible profiles \(x\) contributes one mass polynomial, since one may distribute the prime factors of \(N\) between the coordinates and a residual slot. On offsets \(j=3z\) the periodic contribution is just \(C(0)\). The mass polynomials all vanish at \(j=(-1,\ldots,-1)\), as \(d>K\). Hence the mass and that one constant can be distinguished on this phase.

There are \(2r+1\) **common** nonnegative whole-turn samples identifying \(A\) and \(C(0)\) for all mixtures, even signed. For every list of at most \(2r\) mass profiles, take a basis of their span together with the constant, of dimension \(b\le 2r+1\). On the first \(b\) sample positions the evaluation determinant is a nonzero polynomial in the sample coordinates. Indeed evaluations on the nonnegative grid span the dual, since a polynomial vanishing there is zero. Take the product of these determinants. It is nonzero and its degree is at most
\[
 (H+1)^{2r}(2r+1)d .
\]
Choose all coordinates in the integer interval from zero to this degree, avoiding its zero set. Such a point exists by repeated univariate interpolation. The difference of two candidates belongs to one of the tested spaces, proving the assertion. The offsets are three times the chosen coordinates. If all constituents are unweighted and repetitions counted, there are at most \((H+1)^r\) candidates for their mass polynomials but potentially several colors per profile. One sample suffices in that case by taking the product of nonzero differences of the **phase polynomials** themselves over the finite population, including their constants. One may bound the population by \((2\tau(N)H+1)^r\) using the possible coefficients in [the model](HelixForward.md#arbitrary-positive-half-height).

## Why positivity saves visits

Expand \(A\) in monomials \(\prod_{i\notin S}(1+j_i)\). By the mass formula every positively weighted constituent contributes strictly positive coefficients precisely for all subsets of \(\{i:x_i>1\}\). Consequently the nonzero indices of \(A\) form a known downward-closed family \(\mathcal U\), a union of at most \(r\) such power sets. If \(A=0\) the mixture is zero. Otherwise \(|\mathcal U|\le1+r(2^K-1)\).

On a binary offset \(b\) the function \(Q(b)=(-1)^{|b|}C(b)\) is a multilinear polynomial supported on \(\mathcal U\). Each factor with \(x_i=1\) becomes identically one after multiplying by \((-1)^{b_i}\). For every nonempty \(S\in\mathcal U\), query at \(\mathbf1_S\) and subtract the known mass. The empty value is already known. Subset summation on \(\mathcal U\) is triangular with ones on the diagonal, so these values recover \(Q\). The resulting binary table gives all of \(C\) by the zero-sum recurrence in each coordinate. This proves the first two bounds. If desired, the whole-turn samples can be selected in strictly increasing disjoint coordinate boxes of the same side length by translating each box in the determinant argument. Once the mass is known, any requested binary phase can be visited by moving forward at most two steps per coordinate and subtracting the mass at the location actually used.

## A signed obstruction even for two actual traces

Suppose \(3\mid N\). Choose the profile \(x_i=3\) at one unknown index and all other entries one. Fix the nonzero coefficient supplied by [hidden_labels](../../../../liu-cylinder/research/hankel/HelixCover.lean#L22) in the same way for every index, and take the difference of the two ellipse counts from its single grid. Its mass cancels. The resulting function is a common nonzero constant times
\[
 \chi(j_i)\prod_{h\ne i}\chi(1+j_h).
\]
These \(d\) functions are distinct by the binary unit visits. At any one visit the \(d\) possible answers take at most two values. If no coordinate equals two modulo three, the product outside the selected position can be reconstructed from the common sign of the baseline factors. Only residues zero and one occur, giving zero or a common nonzero answer. With a unique two only that location could give a nonzero answer. With more than one two all answers vanish. The required number of deterministic adaptive readings is therefore at least \(\lceil\log_2d\rceil\). On this family the bound is attained by putting the binary digits of the indices into successive phase rows.

At \(N=6\) one may take the actual starts \(2p_i^2\) if the residual prime 2 is omitted from the axis list. Indeed \(M(2)=4,D(2)=-2\) in the notation of [the lattice example](PrimeTrade.md), hence \(M(2p_i^2)=12\) and the coefficient is independent of \(i\). More generally the same decision-tree argument on sums over unknown subsets of \(a\) indices requires at least \(\log\binom da/\log(a+1)\) observations, using \(2a\) signed copies. A single visit has at most \(a+1\) possible outcomes.

## A matching fixed order for bounded sparsity

After the common mass probes it suffices to capture the periodic differences. For any fixed list of at most \(2r\) profiles these differences lie in a space of dimension at most \(2r\) of binary multilinear polynomials of degree at most \(L\), after the same sign normalization. A nonzero such polynomial is nonzero at a uniform binary vertex with probability at least \(2^{-L}\). Fix all variables outside a highest-degree monomial. Its coefficient persists, so at least one assignment of the remaining variables gives a nonzero value.

For one space, a fresh independent uniform row raises the current rank with conditional probability at least \(2^{-L}\) while it remains deficient. Count every later row as a success after full rank. If \(Z\) is the number of successes in \(m\) trials, iterated conditioning gives
\[
 \mathbb E\,2^{-Z}\le (1-2^{-L-1})^m .
\]
Failure implies \(Z<2r\), so its probability is bounded by \(2^{2r}e^{-m2^{-L-1}}\). A union bound over at most \((H+1)^{2r}\) lists gives a fixed successful set of
\[
 m=\left\lceil 2^{L+1}\big(2r\log(2(H+1))+1\big)\right\rceil
\]
additional binary probes. This is an existence proof, independent of the actual coefficients. For fixed \(N=6,r\ge2\) the worst-case signed cost grows as \(\Theta(\log d)\), while the adaptive nonnegative cost stays bounded.
