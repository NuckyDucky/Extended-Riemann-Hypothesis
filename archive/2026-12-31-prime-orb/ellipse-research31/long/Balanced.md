# All arithmetic tables through the square root, with a squarefree principal exterior

**Written result.** Combine [AllOrders](../gao/AllOrders.md) with two different delays in the same kernel. For every fixed \(\epsilon>0\) the coupled reading of [Long](../../ellipse30/Long.md) can be evaluated up to \(O_\epsilon(Z^{1/2+\epsilon})\) from arithmetic tables through **\(\sqrt Z\)**. The outer indices are squarefree products of at least R principal split primes in the identity residue class, for arbitrary fixed \(R,M\). The interior uses a nonnegative table supported on products of those same primes, and the original turn prime powers. The price includes a very large fixed small-prime cutoff and a finite number of Taylor constants. No bound on the new signed sum is assumed. This unconditional formula improves the input heights attainable by the [induction argument](Bootstrap.md).

## Formula

Fix \(0<\sigma<\min(1,2\epsilon)\) with \(1/\sigma\) nonintegral. Use the parameters of AllOrders, namely \(D=6\varphi(M)\), \(N=16R\), and a fixed \(z>\max(23,(ND)^{1/\sigma})\) exceeding the prime factors of M. Let \(\mathcal P\) denote the principal split primes \(p>z\) with \(p\equiv1\bmod M\). Put
\[
 g(m)=\begin{cases}(ND)^{\Omega(m)}&p\mid m\Rightarrow p\in\mathcal P,\\
                    0&\text{otherwise},\end{cases}
 \qquad G(s)=\sum g(m)m^{-s}.
\]
For squarefree d supported on \(\mathcal P\), \(k=\omega(d)\ge R\), set \(u(d)=(-ND)^k w_R(k)\), with the bounded positive weight from [Identity](../gao/Identity.md). Else set \(u(d)=0\). As usual \(g(1)=1\). Write \(\lambda(n)=(\Lambda_0-\Lambda_1)(n)\) for the nonnegative turn prime-power table, \(B=-F'_0/F_0+F'_1/F_1\). Use the real Hermite polynomial \(P_v\) matching
\[
 v^{s-1}\left(B(s)-\sum_{n\le v}\lambda(n)n^{-s}
                               -\frac{v^{1-s}}{s-1}\right)
\]
at \(s=1/j,\ 1\le j\le\lfloor1/\sigma\rfloor\), through the fixed orders specified in AllOrders. Define
\[
 J_v(t)=V(t)+(P_v(-x\partial_x)W)(t),\qquad
 V(t)=\frac1t\int_t^\infty W(y)\,dy .
\]
Set \(Y=\sqrt Z\). For all sufficiently large Z,
\[
\begin{split}
 T_0(Z)-T_1(Z)=&
 \sum_{d<Y} u(d)\sum_{m<Y}g(m)
 \left[
 -\sum_{Y/d<n\le Y}\lambda(n)W(dmn/Z)
 -Y J_Y(dm/Y)+\frac{Y}{d}J_{Y/d}(m/Y)\right]\\
 &\hspace{25mm}+O_{\sigma,R,M,z,W}\big(Z^{(1+\sigma)/2}(1+\log Z)^C\big).
                                                               \tag{1}
\end{split}
\]
Here C is fixed once the interpolation orders are fixed. All three variable arithmetic tables stop at Y. So does the data for computing each \(P_{Y/d}\), including the \(n\le v\) endpoint. The fixed Taylor constants of B are separate. The formula makes no assertion that enumerating all triples costs only \(O(Y)\) time.

## Proof

For \(v\ge1\) use the complete delayed kernel
\[
 K_v(x)=\sum_m g(m)
  \left[\sum_{n>v}\lambda(n)W(mnx)-v J_v(vmx)\right].
\]
We need the following two estimates proved by the representation argument in AllOrders. The [induction note](Bootstrap.md) also checks its multiplicity and holomorphy inputs.
\[
 \begin{aligned}
 T_0(Z)-T_1(Z)&=\sum_{d<Y}u(d) K_Y(d/Z)
                    + O(Z^\sigma Y^{1-\sigma}(1+\log Y)^C),\\
 |K_v(x)|&\ll x^{-\sigma}v^{1-\sigma}(1+\log v)^C .
 \end{aligned}
\]
The second estimate is uniform in \(v\ge1,x>0\). It follows from the \(j=0\) continuation, all real pole corrections and the vertical estimate on the line \(\Re s=\sigma\). The first uses \(Y<Ze^{-c}\) for large Z. No induction hypothesis on the size of T enters these estimates.

Now subtract \(K_{Y/d}(d/Z)\) **individually** for each \(d<Y\). Its absolute value is bounded by
\[
  C' (Z/d)^\sigma(Y/d)^{1-\sigma}(1+\log Y)^C
   =C' Z^\sigma Y^{1-\sigma}(1+\log Y)^C/d.
\]
This is the key cancellation of the two powers of d. Since \(w_R\) is bounded,
\[
 \sum_{d<Y}|u(d)|/d\ll\prod_{p\le Y}(1+ND/p)
                      \ll(1+\log Y)^{C'}.
\]
Thus the sum of all subtractions fits the same error with an enlarged logarithmic power. Expanding the difference **after** this bound cancels every prime-power input above Y. Its remaining prime-power terms have \(n>Y/d\), forcing \(m<Z/(dn)<Y\), since W is supported below 1. The two correction functions also vanish for \(m\ge Y\). The result is (1).

The bound implies \(O_\epsilon(Z^{1/2+\epsilon})\) by the strict choice of \(\sigma\). For each fixed J in Long choose \(\epsilon<49/(2J+102)\), so that throughout the shell the replacement error is \(o(\sqrt Z b^{49})\). Therefore the one-sided inequality for the displayed finite sum with an adjustable constant is equivalent to the original test (5) for the fixed bump. No power-saving bound for the finite sum follows solely from the replacement error.

## Reciprocal heights and the sign of the continuous subtraction

More generally choose \(1<Y<Ze^{-c}\) with \(Y\ge\sqrt Z\). Then \(d<Z/Y\le Y\), so \(Y/d\ge1\) throughout. The same proof has \(d,m<Z/Y\), \(n\le Y\), arguments \(Ydm/Z,\ Ym/Z\) in the correction terms, and cost \(O(Z^\sigma Y^{1-\sigma}(1+\log Z)^C)\). The choice \(Y=\sqrt Z\) equalizes the input heights. In (1), the V portion of the two corrections combines to
\[
 \frac{Z}{dm}\int_{m/Y}^{dm/Y} W(t)\,dt\ \ge0 .
\]
It is the continuous counterpart of the **negative** finite sum over \(Y/d<n\le Y\), by substituting \(t=dmn/Z\). The derivative terms from \(P_Y,P_{Y/d}\) must be retained. This comparison preserves the sign of the discrepancy before multiplication by the alternating outer table.

## A nonnegative exterior with a subpower cost

In (1) one may replace the alternating coefficient u by a strictly positive one on the same selected support, at the expense of a factor \(Z^{o(1)}\) in the replacement errors and the coefficient envelope. Take \(K=\max\{k:k!\le Y\}\). Any squarefree \(d<Y\) has \(\omega(d)\le K\) since distinct ordered primes satisfy \(p_j\ge j+1\). Also \(K=O(\log Z/\log\log Z)\). For \(h=\omega(d)\) add to u, only on the squarefree products of primes in \(\mathcal P\), the coefficient
\[
  C_K D^h\sum_{j=0}^R (-1)^{R-j}\binom Rj j^h,\qquad
  C_K=\frac{2R^R}{R!}\left(\frac NR\right)^K,\quad 0^0=1.
\]
The sum is the number of onto functions from h labels to R bins, so vanishes for \(h<R\). For \(R\le h\le K\) it is at least \(R! R^{h-R}\) by filling the first R positions bijectively. The added term is therefore at least \(2(ND)^h\). Since \(0<w_R(h)<2\), the modified coefficient is positive. It is at most \((2+C_K)(ND)^h\) on the same range.

For each j in this formula the coefficients \( (jD)^h\) are precisely \([S_j]\) in AllOrders, and \(j\le R<2R\). The error after the first delay is covered by the same auxiliary contour bound. After the second delay it is covered by the harmonic bound above since \((jD)^h\le(ND)^h\). Thus the added sum costs \(O(C_K Z^{(1+\sigma)/2}(1+\log Z)^C)\), still \(O_\epsilon(Z^{1/2+\epsilon})\) with the strict \(\sigma<2\epsilon\). These coefficients depend on Z. The bounded multipliers of the original presentation have been traded for positivity, and one still needs a cancellation estimate inside the signed bracket of (1). The change alone does not show that the sum of its positive parts is small.

The [finite verifier](VerifyBalanced.py) checks [499 exact rational differences](BalancedResult.json) with dense synthetic signed coefficients and delay-dependent corrections. Its purpose is to test signs, endpoints and the algebra of the second subtraction. It does not test the asymptotic contour estimate.
