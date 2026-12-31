# Fixed populations of the original long inverse by one prime-number estimate

**Written proof, independent of the generating-parameter route.** Use the original kernels from [Long](../../ellipse30/Long.md), with **no** extra Taylor conditions. The prediction and the question about the two-prime contribution came from the lead researcher. Here is a direct convolution proof by separating one prime. An analytic proof of the prime-number estimates used in that step is included below.

Write \(L=\log Z,\ z=L^2\), and fix \(k\ge1,\ 0<\delta<1\). Let \(B_{i,k}\) be the sum of \(\mu_i(d) K_i(d/Z)\) over \(Z^{1-\delta}\le d\le Z\) with exactly k rational primes above z occurring to exponent one. Define
\[
 B(z)=\prod_{p\le z} P_{0p}(1/p),\qquad
 \kappa=\int_0^1 K_0(x)\log x\,dx=\Phi'_0(1).
\]
The second equality follows since \(\Phi_0(1)=0\) and \(\widehat W(1)=1\). Then, for each **fixed** k,
\[
 \boxed{\displaystyle
 B_{0,k}-B_{1,k} =
 \frac{(-1)^{k-1} Z B(z)}{L^2}
       \frac{(\log L)^{k-1}}{(k-1)!}\,(\kappa+o(1)).}                  \tag{1}
\]
In fact \(B_{1,k}\ll_{A,k} Z L^{-A}\) for every fixed A, and \(B(z)\sim c_0/\log z\) with \(c_0>0\). The formula is independent of the particular normalized bump at leading order. The normalization \(\int W=1\) and the derivative correction in the original \(K_0\) are important here.

For \(\kappa<0\) the two-prime term is positive, asymptotic to \(-\kappa c_0 Z/(2L^2)\). The sign determination is a separate numerical inequality on the Laurent coefficients, see below. This contribution alone exceeds \(C\sqrt Z b^{49}\) for every fixed C and sufficiently large b throughout \(Z\ge b^{2J+98}\), \(J\ge1\). It cannot be priced separately by that budget.

## Reduction to one large prime

Use the following consequences of the Euler table and the analytic estimates proved at the end:
\[
 \Theta_i(x)=\sum_{p\le x}a_i(p)\log p
  =[i=0]x+O_A(x(\log(2x))^{-A}),\qquad
 \sum_{p\le x}\frac{a_0(p)}p=\log\log x+C+o(1).
\]
Partial summation gives the second formula, and \(\log P_{0p}(1/p)=-a_0(p)/p+O(1/p^2)\) gives the assertion on B. The absolute value of every prime entry of either row is bounded by \(a_0(p)\).

An allowed d has unique factorization
\[
 d=e\,p_1\cdots p_k,\qquad z<p_j\le Z,\qquad
 e=s\,w^2,
\]
where the primes \(p_j\) are distinct and coprime to e, s is supported on primes at most z with exponents at most two, and w is squarefree on primes larger than z. The primes are unordered. The product of their inverse coefficients is \((-1)^k\prod a_i(p_j)\), and the remaining coefficient is \(\mu_i(e)\). For either row
\[
 \sum_e \frac{|\mu_i(e)|}{e}(1+\log e)^2\ll (\log z)^C.                \tag{2}
\]
Indeed take the absolute Euler product at \(1-1/\log z\) and use \((1+\log e)^2\ll(\log z)^2 e^{1/\log z}\) where e denotes the integer variable. Small primes cost a power of \(\log z\) by \(\sum_{p\le z}1/p\ll\log\log z\), and the factors supported at squares beyond z cost a bounded product. In the same notation the tail restricted to \(p^2\mid e\) for \(p>z\), with weight \(1/e\) only, costs \(O((\log z)^C/p^2)\).

The kernels and their log derivatives vanish faster than every power at zero. We may extend the original lower d cutoff to 1 at \(O_A(Z^{-A})\) cost by \(|\mu_i|\le\tau\). Terms with \(d\le Z^{3/4}\) likewise cost less than any prescribed inverse power. Terms with \(e>Z^{1/4}\) have total absolute size \(O(Z^{1-\xi+o(1)})\) for some fixed \(\xi>0\). To see this, count ordered choices of the k primes by \(O_k((Z/e)(1+L)^{k-1})\) with their weights bounded by \(2^k\). The sum of \(|\mu_i(e)|/e\) over that tail is bounded by \(Z^{-1/16}\sum_e|\mu_i(e)|e^{-3/4}=Z^{-1/16+o(1)}\), since the log of the last product is \(O(z^{1/4}+\sum_{p>z}p^{-3/2})=o(L)\). Thus on the effective range at least one \(p_j\) has \(\log p_j/L\ge1/(2k)\).

Choose a smooth \(\psi\) taking values in \([0,1]\), zero on \((-\infty,1/(3k)]\) and one on \([1/(2k),\infty)\). Let \(\chi\) be smooth and bounded on \([0,k]\), equal to \(1/t\) for \(t\ge1\). Write \(v_j=\log p_j/L\). Partition by the weights \(\psi(v_j)\chi(\sum_\ell\psi(v_\ell))\). Their sum is one on the effective range, and they are bounded everywhere. By symmetry, choose the last prime p and divide by \((k-1)!\) for the ordered remaining primes. For these put
\[
 d'=\prod_{j<k}p_j,\quad v=\log d'/L,\quad
 S=\sum_{j<k}\psi(v_j),\qquad
 G_S(t)=\frac{\psi(t)\chi(S+\psi(t))}{t}.
\]
Extend \(G_S\) by zero below the threshold. It and its first two derivatives are bounded uniformly for \(0\le S\le k-1\).

## Evaluating the selected prime

For \(x=Z/(ed')\), the selected sum after removing its overall minus sign is
\[
 \frac1L\sum_{p} a_i(p)\log p\,G_S(\log p/L)K_i(p/x).
\]
Here temporarily allow the selected prime to equal another \(p_j\) or to divide e. All contributing p exceed \(Z^{1/(3k)}>z\) for large Z, and none exceed Z. Excluding a coincidence with one of the other \(k-1\) primes costs at most
\(O_k(x Z^{-1/(3k)})\) for each choice of \(e,d'\), since if present \(x\ge Z^{1/(3k)}\) and each summand is bounded. For \(p\mid e\) the number of possible such p is at most \(3k\) whenever \(e\le Z\), giving the same error. When \(e>Z\) all terms vanish. After summation these errors are negligible by (2) and the reciprocal prime sums.

Partial summation using \(\Theta_i\) now gives, uniformly in all the remaining parameters,
\[
 [i=0]\frac{x}{L}\int_0^1 K_0(u)G_S(1-v+(\log u-\log e)/L)\,du
       +O_{A,k}(x L^{-A}).
\]
Indeed the argument of the prime-number estimate is at least \(Z^{1/(3k)}\) on the support. The derivative bound follows by integrating the absolute derivative of \(G_S(\log t/L)K_i(t/x)\) times t, which is \(O_k(x)\). The extension by zero makes this valid even when \(x<1\).

Expand at \(1-v\), **before summing e**. Since \(\int K_0=0\), both the constant term and the coefficient multiplying \(\log e\) vanish. The answer is
\[
 [i=0]\,\frac{x\kappa}{L^2}\,G'_S(1-v)
 +O_k\!\left(\frac{x(1+\log e)^2}{L^3}\right)
 +O_{A,k}(x L^{-A}).
\]
The integral of \(|K_0(u)|(1+|\log u|)^2\) is finite. Thus the summed error is \(O_k(Z(\log L)^C/L^3)\), negligible even against the small factor \(B(z)\). The signed row uses just the prime-number error and the preceding power-saving tails.

For the main term, the sum over e is now exact:
\[
 \sum_{(e,d')=1}\frac{\mu_0(e)}e
 =B(z)\prod_{\substack{p>z\\p\nmid d'}}(1+\xi_p/p^2)
 =B(z)(1+O(1/z)).
\]
This proves why the absolute moment estimate for the error did not destroy the signed smooth factor.

## Remaining prime variables

For \(k=1\), \(G'_0(1)=-1\). For \(k>1\), set \(P=\sum_{z<p\le Z}a_0(p)/p\sim\log L\). The ordered distinct tuples have total weight \(P^{k-1}(1+o(1))\) because a repeated pair loses \(\sum_{p>z}O(1/p^2)\). For any fixed \(\eta>0\) the tuples with some \(p_j>Z^\eta\) contribute at most \(O_{k,\eta}(P^{k-2})\) by the same prime-number formula. On the remaining tuples, for small enough \(\eta\) depending on k, \(S=0\) and \(G'_S(1-v)=-(1-v)^{-2}=-1+O_k(\eta)\). Let Z tend to infinity and then \(\eta\downarrow0\). Combining the result with \((-1)^k/(k-1)!\) proves (1).

## The higher even sum

The same classical zero-free argument below gives \(T_i(Z)=O_A(Z/L^A)\) by Mellin shift or partial summation over the prime powers, since \(\int W=1\). Combine with [Long (4)](../../ellipse30/Long.md) at \(h=1\) and its negligible lower tail. Consequently for every fixed even \(r\ge2\),
\[
 \sum_{\substack{k>r\\ k\ {\rm even}}} (B_{0,k}-B_{1,k})
   =-\sum_{\substack{2\le k\le r\\ k\ {\rm even}}}(B_{0,k}-B_{1,k})
     + O_A(Z/L^A).
\]
In particular the higher even population cancels the two-prime block up to \(o(Z/L^2)\), and if \(\kappa\ne0\) cancels each fixed initial even segment to relative \(o(1)\). This is an ordinary prime-number-scale saving. An error \(O_A(Z/L^A)\) for every fixed A is not a power-saving estimate and does not settle Long (5). No summation of the nonuniform fixed-k asymptotic over growing k has been used.

## Prime-number input without a zero-location assumption

Here are details for the analytic input. Use the Euler factors and the elementary polynomial vertical bounds from [Principal](Principal.md). The series \(H=F_0F_1^2\) has nonnegative coefficients in \(-H'/H\) from its explicit local denominators \((1-T^f)^{6/f}\) and \((1-T)^3\) at 23. Its pole at 1 is simple since \(F_1(1)\ne0\), also immediate from \(H(\sigma)\ge1\) as \(\sigma\downarrow1\). Neither \(F_i\) has a zero on \(\Re s>1\) by absolute Euler convergence.

For \(G=F_0,F_1,H\) and \(|t|\ge4\), the disk with center \(2+it\) and radius \(7/4\) is free of poles, satisfies \(|G|\le(2+|t|)^C\) after enlarging C, and has center value bounded away from zero by the absolutely convergent product. Jensen gives \(O(\log(2+|t|))\) zeros in radius \(3/2\). On the disk of radius \(5/4\),
\[
 G'/G(s)=\sum_{|\rho-(2+it)|\le3/2}\frac1{s-\rho}+O(\log(2+|t|)).
\]
To see this divide by the polynomial of the listed zeros with multiplicity. The quotient is bounded by a polynomial in height on the outer circle since each removed distance is at least \(1/4\), hence also inside. Its center value has modulus at least a negative power of height. A logarithm of the quotient exists inside radius \(3/2\). Borel–Carathéodory and Cauchy on intermediate radii give the displayed derivative bound.

Nonnegativity and \(3+4\cos t+\cos(2t)\ge0\) give
\[
 0\le -3 H'/H(\sigma)-4\Re H'/H(\sigma+it)-\Re H'/H(\sigma+2it)
\]
for real \(\sigma>1\). At any fixed nonzero t a zero at \(1+it\) gives a contradiction by letting \(\sigma\downarrow1\), since the simple pole contributes 3 and the zero costs at least 4 in the principal part. For a zero \(\beta+it\) near 1 at large height, all zero terms in the real part of the local expansion have the same sign. Hence
\[
 0\le \frac3{\sigma-1}-\frac4{\sigma-\beta}+C\log(2+|t|).
\]
Taking \(\sigma=1+a/\log(2+|t|)\) for sufficiently small fixed \(a>0\) excludes \(\beta>1-a/(10\log(2+|t|))\). Compactness handles bounded heights, including the punctured neighborhood of the pole. Thus neither \(F_i\) vanishes in \(\Re s\ge 1-c/\log(2+|\Im s|)\) for sufficiently small fixed c. The same disk estimates give \(F_i'/F_i=O(\log^2(2+|t|))\) in a narrower region near that line at large heights, with the pole treated separately at bounded heights.

Finally take x a half-integer, \(b'=1+1/\log x,\ T=\exp(\sqrt{\log x})\). Truncated Perron applied to \(-F_i'/F_i\) costs \(O(x\log^2 x/T)\): the error on each coefficient is bounded by \((x/n)^{b'}\min(1,1/(T|\log(x/n)|))\) times \(O(\log n)\), by the elementary truncated step integral. Outside \([x/2,2x]\) sum absolutely. Inside use \(|\log(x/n)|\gg |n-x|/x\) and the harmonic sum. Shift the integral to \(1-c' /\log T\) with \(c'>0\) sufficiently small. The only residue is \([i=0]x\). Horizontal integrals cost \(O(x\log^2 T/T)\) and the new vertical line costs \(O(x^{1-c'/\log T}\log^3 T)\) by the derivative estimates. This proves the asserted prime-number error with any fixed logarithmic saving, also for arbitrary x by rounding, after discarding higher powers at \(O(\sqrt x\log^2 x)\). The proof does not shift to a fixed line left of 1 for either logarithmic derivative.

## Laurent coefficient

Writing \(F_0(1+w)=R/w+C_0+C_1w+C_2w^2+O(w^3)\), direct differentiation gives
\[
 \kappa=-3C_2+3C_0C_1/R-C_0^3/R^2 .
\]
The asymptotic above is valid regardless of its sign. The [independent theta proof](../harmonic/MomentSign.md) establishes \(\kappa<0\), and the lead's [rational bounds](../obstruction/Population.md) give \(-0.307<\kappa<-0.291\). The same reference gives the evaluation \(c_0=e^{-\gamma}/R\), also immediate by combining \(P=\lambda+\gamma+o(1)\) in [Transition](Transition.md) with the Mertens expansion for the difference of the two prime sums.
