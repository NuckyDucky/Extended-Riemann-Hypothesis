# One-sign outer sums over squarefree principal products alone

This written alternative trades away the rapid decay of the inner kernel in exchange for the strongest support restriction of these reductions. Combine the twisted denominator of [Identity](../gao/Identity.md) with the delay of [Delay](Delay.md).

Fix \(M\ge1\), \(D=6\varphi(M)\), take \(z\ge\max(23,4D^2)\) larger than all prime factors of M, and let \(\mathcal P\) denote the principal split primes \(p>z\) congruent to \(1\bmod M\). When \(M=1\), \(z=23\) is also permitted because the first principal split prime is 59, as is verified by [direct counting](Result.json). Use
\[
 G(s)=\prod_{p\in\mathcal P}(1-Dp^{-s})^{-1},\qquad C(s)=G(s)/H(s)
\]
initially on \(\Re s>1\). The quotient C is defined by local multiplication. At marked p its factor is \((1-T)^D/(1-DT)\), \(T=p^{-s}\). At every other prime it is the inverse local polynomial of H. Since \(D/\sqrt{p}<1\) at marked primes, and all unmarked primes above z have no linear term, this product converges absolutely on \(\Re s\ge\sigma>1/2\), with the absolute coefficient norm bounded by \(\exp(O_{M,\sigma}(1+z^{1-\sigma}/\log z))\). This uses only the sum over small primes as in [Principal](Principal.md) and the convergent sum over \(p^{-2\sigma}\). The same bound holds for fixed z. The meromorphic extension \(G=HC\) thus needs no zero-free region.

Use the complete delayed kernel (1) of Delay with \([G]\) in place of \(c_N\) and Taylor matching at 1 through degree \(D(r+1)\). Write this kernel \(K^G_Y\), with \(r\ge2\). For \(d\) squarefree and supported on \(\mathcal P\), write \(h=\omega(d)\). The inverse coefficients are exactly \((-D)^h\) there and zero elsewhere. For each \(0\le j\le r-1\) the modified coefficients \((Dj)^h\) on this same set have series
\[
 \prod_{p\in\mathcal P}(1+DjT)=H^j C_j(s).
\]
At a marked prime the local correction \(C_{j,p}=(1+DjT)(1-T)^{Dj}\) has no linear term. The remaining factors are the inverse local polynomials raised to j. Thus for fixed r the same bounds hold as for C, allowing dependence on r. On shifting their integrals to \(\sigma\in(1/2,1)\), the pole at 1 is removed by Taylor matching, exactly as in Delay. The exact unit relation still holds since it takes place on the line 2 before any shift.

For \(Y=Z^\beta,\ 0\le\beta<1,\ z\) fixed or \(z=(\log Z)^2\), this yields
\[
 T_0(Z)-T_1(Z)=
 \sum_{\substack{d<Z/Y,\ d\ {\rm squarefree}\\
                  p\mid d\Rightarrow p\in\mathcal P,\ h\ge r}}
    D^h B_r(h)\,K^G_Y(d/Z)
 +O(Z^{\sigma+\beta(1-\sigma)+o(1)}),                               \tag{1}
\]
where
\[
 B_r(h)=\sum_{k=0}^r(-1)^k{r\choose k}(k-1)^h,\qquad 0^0=1.
\]
The \(k=0\) term gives the original inverse. The others are the auxiliary powers just estimated. The exponential generating function of \((-1)^r B_r(h)\) is
\[
 e^{-x}(e^x-1)^r=e^{(r/2-1)x}(2\sinh(x/2))^r.
\]
All coefficients are nonnegative and those below degree r vanish. For \(r=2\), this gives 2 on positive even h, zero elsewhere. At \(r=3\), the negative weights are \((-1)^h+3-2^h\) for \(h\ge3\), so the two-prime block disappears completely. For larger even r all surviving terms have strictly positive exterior weights. The kernel retains the signed arithmetic fluctuation. The replacement error is a bound on the auxiliary sums only.

A lower cutoff \(Z^\alpha\) with \(0\le\alpha<1-\beta\) is possible at cost
\[
 O(Z^{\sigma+(\alpha+\beta)(1-\sigma)+\alpha\nu+o(1)})
\]
for any fixed \(\nu>0\). Indeed the same Mellin shift gives
\(|K^G_Y(d/Z)|\ll (Z/d)^\sigma Y^{1-\sigma} Z^{o(1)}\), and the absolute table with coefficients \((1+r)^hD^h\) is summable at \(1+\nu\), uniformly in z. There is no rapid-decay claim for this kernel. The cost is \(o(b/m)\) after division by Z in [Receiver](Receiver.md) if
\[
 \alpha+\beta<\frac{100+c^2J}{2J+98+c^2J}
\]
by taking \(\sigma\) close enough to \(1/2\) and \(\nu\) small enough. For the original criterion [Long (5)](../../ellipse30/Long.md) use \(\alpha+\beta<98/(2J+102)\) instead.

## Minimal exponential base for this interpolation scheme

Among real linear combinations of the original sequence \((-1)^h\) with coefficient 1 and finitely many sequences \(j^h\) with distinct integers \(j\ge0\), annihilating \(0\le h<r\) requires at least r auxiliary nodes. Otherwise the polynomial \(\prod_j(t-j)\) has degree less than r, vanishes at every auxiliary node, and is nonzero at \(-1\), contradicting the moment identities. The smallest possible largest auxiliary node is therefore \(r-1\). The Vandermonde system on \(0,\ldots,r-1\) has a unique solution, yielding the finite difference above. For \(r\ge3\) the nonzero highest-node coefficient forces exponential rate at least \((r-1)^h\) as \(h\to\infty\). This is a limitation of the indicated integer-power scheme and leaves other multipliers open.
