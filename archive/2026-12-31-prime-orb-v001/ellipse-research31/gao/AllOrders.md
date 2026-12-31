# All finite orders for a squarefree outer table

31 December 2026. Written theorem building on [Squarefree](../long/Squarefree.md), [Delay](../long/Delay.md) and [Identity](Identity.md). The auxiliary errors here can be pushed to **any fixed positive exponent**. The remaining signed sum has a different inverse and kernel, and no such bound on its own size is proved here.

## The replacement

Use the fixed test \(T=T_0-T_1\) with compact bump from [Long](../../ellipse30/Long.md). Fix \(M\ge1,\ R\ge1,\ N=16R,\ D=6\varphi(M)\). Fix \(0<\sigma<1\), choosing \(1/\sigma\) nonintegral for convenience. Let \(z\) be a **fixed** constant exceeding 23, every prime dividing \(M\), and \((ND)^{1/\sigma}\). Write \(\mathcal P\) for the principal split primes \(p>z,\ p\equiv1\bmod M\). Let \(1\le Y<Ze^{-c}\), with \(c\) the support parameter of the bump. Then there is a real, explicitly finite complete kernel \(K_Y\) below, depending on these fixed choices, for which
\[
 \boxed{\displaystyle
 T(Z)=
 \sum_{\substack{d<Z/Y,\ d\ {\rm squarefree}\\p\mid d\Rightarrow p\in\mathcal P\\
                   k=\omega(d)\ge R}}
 (-ND)^k w_R(k) K_Y(d/Z)
 + O\left(Z^\sigma Y^{1-\sigma}(1+\log Y)^C\right).
 }                                                                    \tag{1}
\]
Here \(w_R(k)\) is the [positive bounded multiplier](Identity.md) with \(|w_R(k)-1|\le(32/49)^R/4\) on the support. Thus **all** outer factors are distinct principal primes in the identity residue class. The weights still alternate due to \((-ND)^k\). For fixed \(\nu>0\), cutting out \(d<Z^\alpha\) costs at most
\[
 O_\nu\left(Z^{\sigma+\alpha(1+\nu-\sigma)}
                  Y^{1-\sigma}(1+\log Y)^C\right).                    \tag{2}
\]
For \(Y=Z^\beta\), any fixed \(\alpha,\beta\ge0\) with \(\alpha+\beta<1/2\) therefore permits error \(o(\sqrt Z)\) by choosing first \(\sigma,\nu\) sufficiently small, then \(z\) sufficiently large, all fixed. For instance \(\alpha=\beta=1/5\) gives a short exterior interval \(Z^{1/5}\le d<Z^{4/5}\) and all inner indices below \(Z^{4/5}\), at an error below the square root. Taking \(\alpha,\beta\) just below \(1/4\) puts both input heights at most \(Z^{3/4+\epsilon}\). This is a bound for changing the statistic, independent of any desired upper bound for the changed statistic.

There is no uniformity in \(\sigma\downarrow0\). For a prescribed fixed cutoff \(z\), the local pole of \((1-NDp^{-s})^{-1}\) at a marked prime limits the available shifts. The denominator multiplicity \(ND\), the possibly enormous lower threshold \(z\), the signed inner kernel and the cost of high \(\omega(d)\) remain genuine prices.

## An elementary representation lemma

Let \(\Gamma\) be any finite group of order \(D\), \(\mathcal R\) its regular complex representation, and \(r(g)\) its trace. Let \(N\ge16\) and \(0\le j\le N/8\) be integers. Then every degree in
\[
 \frac{1+j r(g)t}{1-Nr(g)t}
      =\prod_{n\ge1}\det(1-t^n U_n(g))^{-1}                         \tag{3}
\]
can be supplied by an **actual finite-dimensional representation** \(U_n\) of \(\Gamma\). The assertion is coefficientwise as a formal identity, uniformly in \(g\).

Here is a proof bypassing any free Lie algebra theorem. Start with the quotient on the left. Its positive-degree coefficients are integer multiples of tensor powers of the regular trace. Suppose the factors through \(n-1\) have been constructed. Multiply the quotient by their determinants. The coefficient in degree \(n\) is a virtual character since determinant coefficients are signed exterior power characters and products are tensor products. Name this character \(u_n\). One may compute formally with a virtual representation by dividing the determinants of its positive and negative parts. Hence this coefficient determines a virtual \(U_n\) making the identity correct through degree \(n\). This establishes integrality before any estimates.

Taking formal logarithms and applying Möbius inversion with the substitution \(g\mapsto g^d\) gives
\[
 n u_n(g)=
 \sum_{d\mid n}\mu_{\mathbb Z}(d)
  (N^{n/d}+(-1)^{n/d+1}j^{n/d})r(g^d)^{n/d}.                        \tag{4}
\]
Indeed the coefficient of \(t^n\) in \(t\partial_t\log\) of the product is
\(\sum_{d\mid n} (n/d)u_{n/d}(g^d)\). Substitution and \(\sum_{d\mid m}\mu_{\mathbb Z}(d)=\mathbf1_{m=1}\) prove (4). In particular \(U_1=(N+j)\mathcal R\).

For any irreducible \(V\) of dimension \(v\), its multiplicity in \(U_n\) is the normalized character inner product. This follows directly by averaging the projection onto invariants in \(V^*\otimes U_n\) and Schur's lemma, extended additively to virtual representations. For \(n\ge2\), the \(d=1\) term contributes at least \((63/64)v(ND)^n/D\) to **\(n\) times** the multiplicity since \(r(1)=D\) and \(r(g)=0\) elsewhere. All other terms have total modulus at most
\[
 \frac98 v\sum_{m=1}^{\lfloor n/2\rfloor}(ND)^m
 \le \frac98\,v\,\frac{(ND)^{\lfloor n/2\rfloor}}{1-1/(ND)}.
\]
The first contribution strictly dominates: \((ND)^{\lceil n/2\rceil}/D\ge N\ge16\). Each multiplicity is therefore positive. Complete reducibility follows by averaging a Hermitian inner product. This proves (3). At \(n=2\) the character is the exterior-square comparison of [Identity](Identity.md).

In fact the same positivity argument works at every \(0\le j<N\) for even \(D\ge6,\ N\ge2\) after checking \(n=2\) separately. There
\[
 U_2=(N+j)\left(\bigwedge^2\mathcal R\ \oplus\
            \tfrac{D(N-j-1)}2\mathcal R\right)
\]
when \(D\) is even. For \(n\ge3\) the lower coefficient \(1-(j/N)^n\ge1/N\) suffices since \((ND)^{\lceil n/2\rceil}/(DN)\ge ND\ge12\) and one can replace \(9/8\) by 2. At \(n=2\) this extended range gives nonnegativity, not always strict positivity. For \(\Gamma=(\mathbb Z/2)^3,\ j=N-1\), the regular representation is the sum of the eight distinct sign characters, so its exterior square has no trivial component. Only the first range is needed here.

## Why the arithmetic quotient has these local factors

On \(\Re s>1\) put
\[
 G(s)=\prod_{p\in\mathcal P}(1-NDp^{-s})^{-1},\qquad
 S_j(s)=\prod_{p\in\mathcal P}(1+jDp^{-s}).
\]
The coefficients \([G^{-1}](d)\) are \((-ND)^{\omega(d)}\) on the prescribed squarefree support and vanish elsewhere. There \([S_j](d)=[G^{-1}](d)(-j/N)^{\omega(d)}\) with \(0^0=1\). In particular \(S_0=1\).

Take \(\Gamma=S_3\times(\mathbb Z/M)^\times\) and the labels \(g_p\) of [Identity](Identity.md). At every \(p>z\), the product \(G S_j\) has precisely the left side of (3) as its local factor with \(t=p^{-s}\). Indeed \(\mathcal P\) is the set where \(g_p=1\). For \(l=\lfloor1/\sigma\rfloor\), it follows that
\[
 G(s)S_j(s)= H(s)^{N+j}
            \prod_{2\le n\le l}\mathcal L_{j,n}(ns)\,C_{j,l}(s).      \tag{5}
\]
Here \(H\) is the product of all twisted sextic factors used in [Identity](Identity.md), and \(\mathcal L_{j,n}\) is the product for \(U_n\). Its irreducible factors are Dirichlet series of periodic characters, their twists by \(\varepsilon\), and the twisted signed ellipse series. They occur with nonnegative integral multiplicities. Their continuations have polynomial strip bounds and possible poles only at argument 1, by [the Poisson calculation](Identity.md). No arithmetic Artin holomorphy conjecture enters. Any dependence between the two prime labels is allowed because the character calculation holds element by element.

In \(C_{j,l}\), use the inverse local polynomials for all omitted primes \(p\le z\) including 23. At \(p>z\) multiply the local quotient by the determinants through degree \(l\). The resulting Taylor expansion starts at \(1+O(p^{-(l+1)\sigma})\) on \(\Re s\ge\sigma\), uniformly because \(ND z^{-\sigma}<1\). This gives absolute convergence. For the contour shift one has the same property in a small open neighborhood of this half-plane by the strict inequalities. Note that (5) for \(j=0\) supplies the continuation of \(G\) itself.

## Exact kernel, shifts and support

Let \(\lambda=\Lambda_0-\Lambda_1,\ B=-F_0'/F_0+F_1'/F_1\), and put
\[
 A_Y=B-\sum_{n\le Y}\lambda(n)n^{-s}-Y^{1-s}/(s-1).
\]
The derivative of \(F_0\) here gives the required residue 1 of \(B\) at 1. For every \(0<s<1\) the theta inequalities from [Identity](Identity.md) give \(F_1(s)>0,\ F_0(s)<0\) on the real axis: the signed theta sum is positive, the mass integral is at most \(2C/(e^{1/C}-1)<1\) since \(t^{s-1}+t^{-s}\le2\) for \(t\ge1\), and the subtracted term is at least 6. Thus there are no singularities of \(A_Y\) at the real interpolation points \(1/n\).

Choose a real polynomial \(P_Y\) matching \(Y^{s-1}A_Y\) at each \(1/n,\ 1\le n\le l\), through order at least the largest possible pole order at this point among the products (5) for \(0\le j<2R\). One may use a bound given by the sum of their factor dimensions. Each Taylor datum is \(O((1+\log Y)^C)\) with fixed degrees. Indeed \(0\le\lambda(n)\le3\log n\) from the two prime tables, so the partial Dirichlet series at \(u<1\) and fixed derivatives cost \(O(Y^{1-u}(1+\log Y)^C)\), offset by \(Y^{u-1}\). At 1 first group \((Y^{s-1}-1)/(s-1)\). Fixed Hermite interpolation gives the same polylogarithmic bound on the polynomial coefficients.

Use
\[
 \widehat K_Y(s)=\widehat W(s) G(s)(A_Y(s)-Y^{1-s}P_Y(s)).
\]
On \(\Re s=2\), expansion gives exactly the finite formula [Delay, (1)](../long/Delay.md) with \([G]\) instead of \(c_N\). Thus \(K_Y(x)=0\) for \(x\ge1/Y\) and \(\sum_d[G^{-1}](d)K_Y(d/Z)=T(Z)\) by convolution with the full row. For each auxiliary \(j\) shift \(S_j(s)\widehat K_Y(s)\) to \(\Re s=\sigma\). The two divisions in \(B\) cancel against factors of \(H^{N+j}\) in (5) before shifting. Every remaining pole is canceled by the Hermite conditions. On this line the finite Dirichlet polynomial and corrections cost \(Y^{1-\sigma}(1+\log Y)^C\) times a fixed polynomial in height. All other factors have polynomial growth and \(\widehat W\) has rapid decay. Therefore
\[
 \sum_d [S_j](d)K_Y(d/Z)\ll Z^\sigma Y^{1-\sigma}(1+\log Y)^C.
\]
Combining the nodes by [the bounded projection](Identity.md) proves (1). Applying the shift with \(j=0\) to the kernel itself gives \(|K_Y(d/Z)|\ll(Z/d)^\sigma Y^{1-\sigma}(1+\log Y)^C\). The absolute squarefree coefficients sum at \(1+\nu\), proving (2).

The continuation used here reaches a fixed positive line. It does not provide a shift of the complete kernel to large negative lines as in [Gao](Gao.md). In particular no polylogarithmic short factor follows from (1).

