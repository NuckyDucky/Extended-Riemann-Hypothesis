# Mixed evaluations and linear separation

Suppose one law of \(Y\) satisfies \(\mathbb E\mathop{\mathrm{rank}}\nolimits\Psi(Y)\ge p\mathop{\mathrm{rank}}\nolimits\Psi(X)\) for all linear matrix tests. [Menus](../simultaneous/matrix/Menus.md) supplies this with \(p\gg1/(w+1)\) for signed legal columns. Let \(\Phi\) be a \(d\)-linear matrix-valued map, \(B=\Phi(X,\ldots,X)\) of rank \(R>0\). Take independent draws \(Y_1,\dots,Y_r\). All arguments here are written over \(\mathbb Q\).

## Direct verification of the binomial recursion

Let \(A_{t,k}\) stack \(\Phi(Y_{i_1},\ldots,Y_{i_k},X,\ldots,X)\) over \(1\le i_1<\cdots<i_k\le t\), with \(A_{t,0}=B\). A stack with no rows has rank zero. Fix \(R\) target-independent columns and use these throughout. Put \(V_{t,k}=\ker A_{t,k}\) in the restricted space and \(D_{t,k}=\dim V_{t,k}\). The new block for \(A_{t+1,k}\) is linear in the new variable \(Y_{t+1}\) and at \(X\) equals \(A_{t,k-1}\). Restricted to \(V_{t,k}\) it has rank equal to the actual gain, and target rank
\[
 D_{t,k}-\dim(V_{t,k}\cap V_{t,k-1})\ge D_{t,k}-D_{t,k-1}.
\]
No nesting of the kernels is needed. Thus the conditional expected new deficit is at most \((1-p)D_{t,k}+pD_{t,k-1}\). The initial conditions \(D_{0,k}=R\) for \(k>0\) and \(D_{t,0}=0\) give
\[
 \mathbb E D_{r,d}\le R\Pr\{\mathop{\mathrm{Bin}}\nolimits(r,p)<d\}.
\]
For a menu of \(M\) tests the probability any final stack has rank at most \(\eta R\), relative to its own target, is at most \(M\Pr(\mathop{\mathrm{Bin}}\nolimits(r,p)<d)/(1-\eta)\). The deficit bound is sharp under this law hypothesis alone. Take \(Y=X\) with probability \(p\) and zero otherwise. Every mixed stack has full target rank exactly when there have been at least \(d\) successes.

## Adaptive source spaces and the unrestricted target excess

Now use the full common source of dimension \(R+D\), and write \(e_{t,k}=\dim B V_{t,k}\). One has \(e_{t,0}=0\), and \(e_{t,k}\) is nonincreasing in time \(t\). For each level \(1\le k\le d\) the new block has target rank on \(V_{t,k}\) at least
\[
 \big(e_{t,k}-e_{t,k-1}\big)_+.
\]
Indeed the quotient by \(V_{t,k}\cap V_{t,k-1}\) maps onto \(BV_{t,k}/B(V_{t,k}\cap V_{t,k-1})\). Summing expected gains over all levels and times gives
\[
 \mathbb E e_{r,d}\le \frac{d(R+D)}{p r}.
\]

A stronger tail estimate need only pay **one** factor \(d\) before exponential decay. Given the past, choose dimensions \(b_k\) between zero and the preceding positive differences, summing to \(e_{t,d}\), possible by telescoping. In \(V_{t,k}\) take \(b_k\) columns on which the target block \(A_{t,k-1}\) is injective. For \(e_{t,d}>0\) let \(Z_{t+1}\) be the sum of new block ranks restricted to these chosen subspaces divided by \(e_{t,d}\). Otherwise set \(Z_{t+1}=1\). The direct sum of the chosen tests is linear in the same input, so \(0\le Z_{t+1}\le1\) and its conditional expectation is at least \(p\). Its numerator is bounded by the total gain of the \(d\) stacks. On \(e_{r,d}\ge\delta R\), all preceding denominators are at least \(\delta R\), giving \(\sum_t Z_{t+1}\le d(R+D)/(\delta R)\). Conditional convexity and Markov's inequality now give, for every \(\lambda>0\),
\[
 \Pr\{e_{r,d}\ge\delta R\}
 \le \exp\left(\lambda\frac{d(R+D)}{\delta R}-pr(1-e^{-\lambda})\right).
\]
One may replace \(dD\) throughout by the sum of individual caps on ranks of the level stacks restricted to \(\ker B\), since rank at each level is at most \(R\) plus this cap. As in [Menus](../simultaneous/matrix/Menus.md), rank loss on a target-injective space chosen after observing the list forces excess at least the dimension lost on that space.

## What polarization buys

For symmetric \(\Phi\), write \(P(z)=\Phi(z,\ldots,z)\). The row span of all \(P\) evaluated on the linear span of the list equals the row span of all mixed evaluations on list elements **including repeats**. One inclusion is expansion and the other follows from
\[
 d!\,\Phi(z_1,\ldots,z_d)=
 \sum_{I\subseteq[d]}(-1)^{d-|I|}P\left(\sum_{i\in I}z_i\right).
\]
Thus it suffices to include the finitely many sums of at most \(d\) list elements, with repetitions allowed. This rank dominates the increasing-index stack. If only a single generic combination is tested, a nonzero target minor of size \(s\) has determinant of degree \(ds\). Apply the binomial recursion to the scalar polarization of the determinant. With probability at least \(1-\Pr(\mathop{\mathrm{Bin}}\nolimits(r,p)<ds)\) the minor is nonzero somewhere on the span. Conditional on this, sampling the coefficients of the combination independently on a grid of size \(L\) misses it with probability at most \(ds/L\), by the univariate root bound and induction in the number of variables. For testing only this determinant one can replace \(p\) by any common lower bound on the chance that a scalar linear test nonzero at \(X\) is nonzero on a draw. For balanced signed networks this gives \(1-O(1/n)\) by [Atoms](../Atoms.md), independently of the matrix rank law.

The full-span test gives an actual height-controlled linear separator. Assume ordered tensor coefficients of \(\Phi\) are integers bounded by \(n^E\), every listed \(Y_i\) has entries bounded by \(n^2\), and \(n=2^w>1\). Suppose the all-tuples stack has rational rank \(\rho\), and
\[
 0<s\le R,\qquad s\le n^b,\qquad (h+b+E+6d)\rho\le hs,\quad h>0
\]
for nonnegative integer exponents. The box argument of [Review](../simultaneous/matrix/Review.md) applies on \(s\) target-independent columns, since there are \(n^4\) coordinates per argument and each projected entry costs at most \(n^{E+6d}\). It gives a nonzero integer vector of height \(n^h\) killing every block, with some row of \(B\) surviving. Applying this row and vector to \(\Phi\) yields a scalar multilinear form \(F\) with integer coefficients bounded by \(n^{h+b+E}\), vanishing on every list tuple, with \(F(X,\ldots,X)\ne0\).

Choose the largest \(j<d\) for which \(F(Y_{i_1},\ldots,Y_{i_j},X,\ldots,X)\ne0\) for some tuple with repetitions. Replace its next \(X\) argument by a variable. The resulting linear mark vanishes on every list entry by maximality, detects \(X\), and has height at most
\[
 n^{h+b+E+6j+2(d-1-j)}\le n^{h+b+E+6(d-1)} .
\]
Here each uncontracted copy of the target contributes only \(n^2\) nonzeros. The same argument requires no symmetry if the ordered all-tuples stack is the object controlled. Strictly increasing tuples alone do not suffice for extracting the mark. For example take distinct coordinate vectors as the list, \(X=e_1\) one of them, and \(P(v)=v_1^d\) with \(d>1\). Every increasing tuple vanishes but no linear separator exists.

If the input bounds are instead on integer **monomial** coefficients of \(P\), use the integral polarization \(d!\Phi\). A safe extra exponent in both bounds is \(\lceil\log_n(d!)\rceil\). A smaller choice is
\[
 \left\lceil\log_n\prod_{a=0}^{d-1}(1+a/n^4)\right\rceil .
\]
Indeed each monomial of degree \(d\) contributes total absolute weight at most \(d!n^E\) across ordered polarization entries. Their total is at most \(d!n^E\binom{n^4+d-1}d\). For a fixed last label the same envelope divides by \(n^4\) by permutation symmetry of the all-monomials upper bound. In this refinement use \(n^2\) per entry of every plugged-in argument, even \(X\), for the final uniform height bound. For \(d\le n^2\) at most one spare exponent is sufficient.

Single readings behave differently. See [Diagonal](Diagonal.md) for the sharp rank loss on genuine degree-\(d\) diagonal substitution and [DiagonalAtoms](DiagonalAtoms.md) for an estimate on small minors.
