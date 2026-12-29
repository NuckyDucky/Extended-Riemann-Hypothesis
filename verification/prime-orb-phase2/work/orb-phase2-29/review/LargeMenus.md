# Many more random columns at the same menu precision

Use [Menus](Menus.md), [Atoms](Atoms.md) and [Invariant](Invariant.md). Put \(n=2^w,\ N=n^4\). Fix any \(0<\delta<1\). Consider
\[
 w\le r\le(1-\delta)N/(3w),\qquad J=1+\log_2(N/(rw)),\qquad s=rw/J .
\]
For \(r\) independent balanced saturated ternary columns, the optimal base-two logarithm of the size of a fixed ternary menu covering a constant fraction of lists is
\[
 \boxed{r(w+\tfrac12\log_2 s+O(1)).}
\]
The upper bound gives coverage \(1-e^{-\Omega(nJ/w)}\). The [inverse argument](SharpReview.md#two-consequences) gives the same lower bound for arbitrary real marks throughout the displayed range. For every fixed \(\epsilon>0\), when \(r\le n^{4-\epsilon}\) the formula simplifies to \(r(w+\tfrac12\log_2 r+O_\epsilon(1))\). The [smaller-list argument](Menus.md) handles \(1\le r<w\).

The upper bound requires only joint invariance under common signed relabeling and an energy bound \(\sum_{i=1}^r\|t_i\|_2^2\le A r n^6\). Allow an additive failure probability for lists violating that bound. The [energy estimate](Menus.md#diagonal-and-full-energy) supplies it at any saturated split under the indicated marginal laws, even with correlated columns. The lower bounds use independent balanced columns. All results here are written proofs.

## Lower bounds

The number of ternary marks of support \(1\le j\le c s\) is at most \(N(2eN/(c s))^{c s}\) by the binomial bound and monotonicity. Here \(N/s=J2^{J-1}\) and \(J>2\). A sufficiently small fixed \(c\) makes its logarithm at most \(rw/2\) eventually, since \(r\ge w\). The probability of annihilating every column for each such mark is at most \((C/n)^r\) by [Atoms](Atoms.md). Thus with probability tending to one there is no such mark. The remaining marks each have probability at most \((C'/(n\sqrt s))^r\) by the same result and Hölder, proving the lower bound.

For unrestricted real marks use the support argument in [Menus](Menus.md) up to \(j\le r/12\). The exceptional probability is at most
\[
 \sum_{1\le j\le r/12}\binom{n^4}j\binom r{j-1}(C/n)^{r-j+1}.
\]
Since \(r\le n^4\), the exponent from powers of \(n\) is at most \(9j-r-1\le-r/4-1\), and the sum tends to zero. This gives \(r(w+\tfrac12\log_2 r-O(1))\), which matches the upper bound up to \(O_\epsilon(r)\) when \(r\le n^{4-\epsilon}\), since then \(s=\Theta_\epsilon(r)\).

## Many collisions outside low-dimensional subspaces

Fix a list satisfying the energy bound. Set
\[
 d=\lfloor NJ/(64w)\rfloor,\qquad
 k=\begin{cases}
 \lceil 8s\rceil&J\ge10,\\
 N/2&J<10 .
 \end{cases}
\]
Eventually \(d\le N/8\), \(k\le N/2\), \(k=O(s)\) and \(kd/N=O(r)\). In the second case use \(N/s=J2^{J-1}\le5120\).

Sample two independent uniform \(k\)-subsets \(x,y\) of all \(N\) cells, identified with binary vectors. Independently sample a uniform sign \(\eta_i\) at each cell. The ternary mark is \(f_i=\eta_i(x_i-y_i)\). Its law is invariant under signed coordinate permutations. For any real subspace \(W\) of dimension at most \(d\), we claim
\[
 \Pr(f\text{ annihilates the list and }f\notin W)\ge
 \mu=(c_A/(n\sqrt s))^r. \tag{1}
\]
Take a pivot set of \(W\), enlarged to size \(d\). Require \(x,y\) to avoid these cells. The probability is
\[
 \left(\binom{N-d}k/\binom Nk\right)^2
 \ge(1-2d/N)^{2k}\ge e^{-O(r)}.
\]
Every nonzero mark on that event lies outside \(W\).

Conditional on avoiding the pivots, let \(Y_j(x)=\sum_i t_j(i)\eta_i x_i\). Orthogonality of signs gives
\[
 \mathbb E|Y(x)|^2\le k A r n^6/(N-d)\le C_A k r n^2.
\]
As in [Menus](Menus.md), for at least half of sign choices, at least half of \(x\) land in an integer ball of at most \((C'_A n\sqrt k)^r\) points. Thus \(Y(x)=Y(y)\) with probability at least \((c'_A/(n\sqrt s))^r\) conditional on avoiding the pivots. The identical pair probability \(\binom{N-d}k^{-1}\) is negligible in both cases.

* If \(J\ge10\), then \(k\le9s\) and \(\log_2((N-d)/k)\ge J/2\) from \(N/s=J2^{J-1}\). Thus \(\log_2\binom{N-d}k\ge4rw\), whereas \(\log_2(n\sqrt s)\le3w\).
* If \(J<10\), the central binomial bound and pivot avoidance give \(\log_2\binom{N-d}k\ge N-\log_2(N+1)-O(r)\). Here \(3rw\le(1-\delta)N\) and \(r=o(N)\).

This proves (1). The subspace may vary arbitrarily. The sampling distribution itself is common to all choices.

## Bad target span

For each target \(G=\sigma\otimes\tau\) made of signed permutations as in [Invariant](Invariant.md), call it bad if the probability over \(f\) of an annihilator with \(\langle f,G\rangle\ne0\) is below \(\mu/(2N)\). The span of bad targets has dimension less than \(N-d\). Otherwise select a basis from the bad targets. Its common orthogonal space \(W\) has dimension at most \(d\). By a union bound over at most \(N\) basis vectors, the probability of an annihilator outside \(W\) is at most \(\mu/2\), contrary to (1).

The signed permutation estimate in [Invariant](Invariant.md) bounds the fraction of bad targets by
\[
 2\exp(-3(n^2-\sqrt{N-d})/(8n))
 \le2\exp(-3d/(16n^3))=e^{-\Omega(nJ/w)}.
\]
By invariance of both the sampler and the list, the probability of a random list with success probability below \(\mu/(2N)\) for the original target obeys the same bound plus the energy failure. Draw \(\lceil 2N n/\mu\rceil\) independent marks. They miss any remaining list with probability at most \(e^{-n}\). Averaging fixes one menu, whose logarithm obeys the theorem because \(5w=O(r)\).

For clarity, the theorem gives a sharp estimate up to an additive \(O(r)\) in the logarithm for each fixed positive \(\delta\). The elementary lower proof for unrestricted real marks near \(r\asymp N/w\) loses \((r/2)\log_2(s/r)\). The [inverse estimate for larger atoms](SharpReview.md#two-consequences) recovers this term, giving the same sharp menu precision for unrestricted real marks on the entire range.
