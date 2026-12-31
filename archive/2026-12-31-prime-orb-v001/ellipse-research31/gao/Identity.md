# A common inverse supported on identity residue classes

31 December 2026. Written proof, with integer and rational checks in [Check.py](Check.py). This develops a different denominator from [Principal](../long/Principal.md). The auxiliary sums can be made smaller than the square root for a fixed cutoff. The **surviving sum** still requires a signed estimate.

## Statement

Use the exact coefficients, prime classification, normalized compact smooth weight \(W\), support \((e^{-c},1)\), and \(T_i\) of [Long](../../ellipse30/Long.md). Thus \(F_0\) is the mass series and \(F_1\) is the signed series. Write \(T=T_0-T_1\). Fix **any** modulus \(M\ge1\), any integer \(R\ge1\), a fixed \(0<\delta<1\), and \(z\ge23\) above all prime factors of \(M\). A prime \(p>z\) is marked if \(a_0(p)=a_1(p)=2\) and \(p\equiv1\bmod M\). Put
\[
 k(d)=\#\{p>z:\ p\text{ marked},\ v_p(d)=1\}.
\]

There are explicit real multiplicative coefficients \(u_N(d)\), a real kernel \(K_N\), and positive weights \(w_R(k)\) for \(k\ge R\) with
\[
 \boxed{\displaystyle
 T(Z)=\sum_{\substack{Z^{1-\delta}\le d\le Z\\ k(d)\ge R}}
 u_N(d) w_R(k(d)) K_N(d/Z) + E(Z).}                                      \tag{1}
\]
One may take \(N=16R\) and \(|w_R(k)-1|\le \frac14(32/49)^R\) on the entire surviving range. For fixed \(M,R,z,W,\delta\) one may take \(E(Z)=O_\epsilon(Z^{1/3+\epsilon})\) for each \(\epsilon>0\). For \(z=(\log Z)^2\) the simpler kernel construction gives \(E(Z)=O_\epsilon(Z^{1/2+\epsilon})\) with the other data fixed. There are growing-\(R\) versions below. In particular (1) with \(R=3\) removes every outer norm having just two large singleton primes, including those with arbitrary repeated large-prime factors. It does not bound that block individually. Odd populations can return.

Every prime power \(p^e\Vert d\) in the support is \(1\bmod M\). For \(p\nmid23M\), the exponent \(e\) is a multiple of
\[
 L_p=\operatorname{lcm}(\operatorname{ord}_M(p), f_p),\qquad
 f_p=1,2,3\quad\text{on principal, inert, turn respectively}.
\]
Here \(\operatorname{ord}_1(p)=1\). Thus every turn in the outer integer occurs at least three times. One can restrict **all** singleton support to the identity of the chosen group, even for a modulus sharing 23. No independence of two splitting conditions is assumed.

A small fixed example is \(M=N=1\). Using only the zero node below gives (1) with \(R=1,\ w_1=1\). Using nodes 0 and \(-1\) instead gives \(2\) on positive even \(k\), zero elsewhere, at \(O_\epsilon(Z^{1/2+\epsilon})\) for \(z=(\log Z)^2\). The cubic-root error uses only nodes of modulus strictly below 1.

## The common denominator and analytic inputs

Define
\[
 H(s)=\prod_{\chi\bmod M} F_{0,\chi}(s) F_{1,\chi}(s)^2,\qquad
 F_{i,\chi}(s)=\sum_{n\ge1}a_i(n)\chi(n)n^{-s},\qquad D=6\varphi(M).
\]
All characters vanish at nonunits. At the trivial character the factor is \(F_0 F_1^2\) times finitely many entire inverse Euler polynomials. In particular \(H\) contains both \(F_i\) as factors, with no division needed below. There is no Euler factor at \(p\mid M\). At unramified \(p\nmid M\) the basic inverse of \(F_0F_1^2\) is \((1-t^{f_p})^{6/f_p}\) with \(t=p^{-s}\). Multiplying its twists gives
\[
 H_p(s)^{-1}=(1-t^{L_p})^{D/L_p}.
\]
Indeed \(\chi(p)\) runs through the roots of unity of order dividing \(\operatorname{ord}_M(p)\) with equal multiplicities. At \(23\nmid M\), use \((1-t^{\operatorname{ord}_M(23)})^{3\varphi(M)/\operatorname{ord}_M(23)}\) instead. There is no appeal to an identification of a compositum. Set \(u_N=[H^{-N}]\) in the half-plane of absolute convergence. Locally at unramified \(p\nmid M\),
\[
 u_N(p^{lL_p})=(-1)^l\binom{DN/L_p}{l}.
\]
At \(M=1\) the Euler table is that of the sextic field, and this algebraic product alone suffices.

Here are details of the analytic inputs to keep track of the poles. Each twist of each ellipse is a finite linear combination of sums over residue cosets modulo \(M\). For a form matrix \(G\), put \(\Theta_r(t)=\sum_{v\equiv r(M)}e^{-\pi t v^tGv}\). Poisson gives
\[
 \Theta_r(t)=\frac{1}{M^2 t\sqrt{\det G}}
 \sum_{w\in\mathbb Z^2}e^{2\pi i w\cdot r/M}
             e^{-\pi w^tG^{-1}w/(M^2 t)} .
\]
Take the Mellin transform after removing the zero vector. Splitting at 1 gives exponentially decaying tails plus the two elementary terms \(1/(M^2\sqrt{\det G}(s-1))-\mathbf1_{r=0}/s\). Division by \(\pi^{-s}\Gamma(s)\) leaves at most a simple pole at 1. The same split with the two sides exchanged expresses the completed series at \(s\) as the completed dual series at \(1-s\) with the indicated prefactor. On any fixed negative line the latter series converges absolutely and the gamma quotient has polynomial growth by Stirling. On a right line above 1 the original series is bounded. The split formula gives at most exponential growth between the lines. Clearing the pole and dividing by a sufficiently high power of \(s+C\), where \(-C\) lies outside the strip, the strip maximum principle with \(e^{\eta s^2}\), then \(\eta\downarrow0\), gives polynomial growth throughout. Cauchy estimates give this also for derivatives. Periodic Dirichlet series used below have the same pole and growth bounds, for example by summing over residue classes and applying Euler–Maclaurin to the shifted powers through any fixed order. For \(F_1\) the residues cancel. For \(F_0\) the pole is simple and positive.

The ratio used to prescribe the kernel moments is
\[
 A(s)=-F_0'/F_0+F_1'/F_1-1/(s-1).
\]
It is regular near 1. Indeed \(F_1(1)\ne0\) follows since \(F_0 F_1^2\ge1\) for real \(s>1\) by its Euler table. For the stronger error we also need regularity at \(1/2\). For a direct verification let \(C=\sqrt{23}/(2\pi)\) and \(d_0=3/2,\ d_1=0\). The two rescaled binary matrices are self-dual up to a quarter-turn. The same split gives
\[
 C^s\Gamma(s)F_i(s)
 =-d_i(1/s+1/(1-s))
 +\int_1^\infty\sum_{n\ge1}a_i(n)e^{-nt/C}(t^s+t^{1-s})\,dt/t .
\]
At \(s=1/2\), \(x=e^{-t/C}\le e^{-1/C}<0.28\). Since \(|a_i(n)|\le\tau(n)\le n\), the signed theta sum is at least \(x[2-(1-x)^{-2}]>0\). The mass integral is at most \(2C/(e^{1/C}-1)<1\), whereas its subtracted term is 6. This verifies both nonvanishings, as in [AngularDip](../../orb-three29/AngularDip.md). The inequality for \(x\) follows already from \(1/C>1.3\) and the first six terms of the exponential series.

## One complete kernel before truncation

Take a real polynomial \(P(s)\) matching the Taylor expansion of \(A\) at 1 through order \(2DN\), and, for the stronger estimate, at \(1/2\) through order \(4D^2N^2\) also. Hermite interpolation gives one such polynomial. Put
\[
 \widehat K_N(s)=\widehat W(s) H(s)^N(A(s)-P(s)).
\]
This is entire. The factors in \(H^N\) cancel the divisions by \(F_i\) algebraically, and the only possible remaining pole at 1 is removed by interpolation since \(H\) has pole order at most \(D\). No reciprocal of either \(F_i\) is shifted independently. The Mellin integral defines \(K_N\). Fixed-line shifts give \(K_N(x)=O_B(x^B)\) as \(x\to0\) for every fixed \(B>0\).

On \(\Re s=2\), expanding \(H^N=\sum c_N(n)n^{-s}\) gives the finite formula
\[
 K_N(x)=\sum_n(c_N*(\Lambda_0-\Lambda_1))(n) W(nx)
       -\sum_n c_N(n)\{V(nx)+(P(-y\partial_y)W)(nx)\},
 \qquad V(y)=y^{-1}\int_y^\infty W(t)\,dt .
\]
In particular \(K_N(x)=0\) for \(x\ge1\). Convolution with \(u_N\) now gives exactly \(\sum_d u_N(d)K_N(d/Z)=T(Z)\) for \(Z>e^c\), as \(V(1/Z)=Z\) and all local derivatives of \(W\) vanish at \(1/Z\). For \(d\ge Z^{1-\delta}\) the inner formula uses only \(n\le Z^\delta\). Shortening the row before establishing its moment cancellation would invalidate the small-\(x\) estimate.

## Auxiliary directions and a second-order cancellation

For \(0\le j<N\) form \(v_j(d)=u_N(d)(-j/N)^{k(d)}\), with \(0^0=1\). Write \(V_j(s)\) for its Dirichlet series. Its local polynomial at a marked prime is \((1-t)^{DN}+D(N+j)t\). At the other primes it is unchanged. Thus \(V_j=H^j C_j\) where \(C_j\) converges absolutely on every half-plane \(\Re s\ge\sigma>1/2\) for fixed parameters. At \(p>z\) the first-degree term in the correction vanishes. The argument for \(j=N\) remains valid up to this point.

To go further encode \(p>z\) by \(g=(g_p,p\bmod M)\) in \(G=S_3\times(\mathbb Z/M)^\times\), with the first component of order \(f_p\). Let \(\mathcal R\) be the regular representation of dimension \(D\), with trace \(r\). The local factor of \(H\) is \(\det(1-t\mathcal R(g))^{-1}\). The coefficient of \(t^2\) in \(V_{j,p}\) equals that of \(\det(1-t\mathcal R(g))^N\) since only the linear coefficient was changed. The residual in \(C_{j,p}\) equals
\[
 \tfrac12\big((N^2-j^2)r(g)^2-(N+j)r(g^2)\big)
 =\operatorname{tr} S_j(g),\qquad
 S_j=(N+j)\left(\bigwedge^2\mathcal R\ \oplus\
                  \tfrac{D(N-j-1)}2\,\mathcal R\right).
\]
Here \(r(g)^2=D r(g)\) and \(\operatorname{tr}\bigwedge^2\mathcal R(g)=(r(g)^2-r(g^2))/2\). These are genuine nonnegative multiplicities since \(j<N\) and \(D\) is even. At \(M=1\), the three multiplicities of trivial, sign and standard components are \(3(N^2-j^2)-2(N+j),\ 3(N^2-j^2)+(N+j),\ 6(N^2-j^2)-(N+j)\).

Decompose \(S_j\) into irreducibles. For explicit justification, average a Hermitian metric to split off invariant subspaces. The abelian factor simultaneously diagonalizes on the resulting representation, and on each character space the \(S_3\) action splits into trivial, sign and standard. Indeed the order-three cycle eigenspaces of the two primitive roots are interchanged by the involution, giving two-dimensional standard copies pairwise, and its fixed space splits by the two signs of the involution. Consequently we have a product \(L_j(s)\) of *nonnegative powers* of Dirichlet \(L(s,\chi)\), \(L(s,\varepsilon\chi)\) and \(F_{1,\chi}(s)\) whose local polynomials match \(S_j\) at \(p>z\). This uses \(\varepsilon(p)=1,-1,1\) on the three types and the quadratic inverse table of \(F_1\). The polar order at 1 is at most \(\dim S_j<D^2N^2\). There is no assumption that different formal group classes occur in independent proportions.

It follows that
\[
 V_j(s)=H(s)^j L_j(2s) C_j^*(s),\qquad
 C_j^*=\prod_p V_{j,p}(s)H_p(s)^{-j}L_{j,p}(2s)^{-1}.
\]
The factors defining \(C_j^*\) are polynomials everywhere. They are \(1+O_{M,N}(p^{-3\sigma})\) for \(p>z\), so this product converges on \(\Re s>1/3\). At finite exceptional primes including 23, use precisely the actual inverse factors of the products, without assuming a regular Frobenius class. In the Mellin integral of \(V_j(s)\widehat K_N(s)Z^s\), the chosen polynomial removes all possible poles at 1 and \(1/2\). Shift to \(1/3+\epsilon\), taking \(0<\epsilon<1/6\) without loss. This gives
\[
   \sum_d v_j(d)K_N(d/Z)=O_{M,N,z,W,\epsilon}(Z^{1/3+\epsilon}).
\]
The comparison identifies why the boundary \(j=N\) is different. Its second-order representation formula has a negative regular summand, and the same shift has no justification there.

## Keeping the multiplier positive and close to one

Choose \(L=2R,\ N=16R,\ x_j=j/N\) for \(0\le j<L\). Set \(B(t)=\prod_{j=0}^{L-1}(1+x_j t)\) and let \(Q(t)\) be its truncation to degree \(R\). Define by Taylor coefficients at zero
\[
 \sum_{k\ge0}w_R(k)t^k =
 \frac{t^RQ(t)B(1)}{(1-t) B(t)Q(1)}
 =\frac1{1-t}+\sum_{j=0}^{L-1}\frac{\lambda_j}{1+x_j t}.
\]
The second expression follows by partial fractions. The numerator and denominator have equal degree, and \(j=0\) represents the constant polynomial. The pole at \(1\) has coefficient 1 as shown. Thus \(w_R(k)=1+\sum_j\lambda_j(-j/N)^k\) exactly, with \(w_R(k)=0\) below \(R\). This proves (1) using the auxiliary estimates and the rapid decay of the complete kernel. Specifically \(\sum_d|u_N(d)|d^{-2}\le\zeta(2)^{DN}\), so the lower tail costs \(O_B(Z^{2-B\delta})\) for fixed data.

For the size, use the absolute coefficient norm on the unit disk. Then \(\|B-Q\|\le 2^L(1/8)^{R+1}\), \(\|1/B\|\le (8/7)^L\), and
\[
 \|B(1)Q/Q(1)-B\|\le 2\|B-Q\|.
\]
Taking partial sums after multiplication by \(1/(1-t)\) proves \(|w_R(k)-1|\le(32/49)^R/4\) at every \(k\ge R\). This construction is important because consecutive finite differences on the original two inverse tables can cost powers growing with \(k\). Here the **multiplier** is nearly constant. The changed denominator still carries large coefficients, e.g. \(u_N(p)=-DN\) at every marked prime. No pointwise comparison of the new and old signed sums follows.

## Uniform expenses and shell parameters

For growing \(R\), take \(W\) from the same fixed Gevrey-2 bump as in [Principal](../long/Principal.md). For fixed \(M,\delta,W\) and \(1/2<\sigma<1\), use only the interpolation at 1. The error in (1) satisfies
\[
 E\ll Z^\sigma\exp\left(O\left(N\log(2N)
 +N z^{1-\sigma}/\log z+N^{1/\sigma}/\log(2N)\right)\right).
\]
For \(1/3<\sigma<1/2\), with both interpolation nodes, the corresponding exponent in the exponential is
\[
 O\left(N^2\log(2N)+N z^{1-\sigma}/\log z+
 N^2z^{1-2\sigma}/\log z+N^{1/\sigma}/\log(2N)\right).
\]
Constants can depend on \(\sigma\). Here are the uniformity details.

* Write \(h=1\) or 2 according to the number of constraints at the two points, i.e. the number of distinct interpolation points. Hermite interpolation has degree \(O_M(N^h)\) and coefficients at most \(\exp(O_M(N^h))\). Indeed take the Taylor polynomial at 1, then multiply the Taylor polynomial of the remaining discrepancy divided by the necessary power of \(s-1\) at \(1/2\) by that same power. Cauchy on fixed small disjoint circles proves the coefficient estimate. On each needed vertical line all meromorphic factors and derivatives are polynomially bounded with fixed constants before exponentiation. The rapid Gevrey bound \(\widehat W(u+it)\ll_u\exp(-c_u\sqrt{|t|})\) follows by integrating by parts \(l\) times with derivative bounds \(C^{l+1}(l!)^2\) and choosing \(l\) a small multiple of \(\sqrt{|t|}\). Integrating against \((C(1+|t|))^{O_M(N^h)}\) costs \(\exp(O_M(N^h\log(2N)))\). This also applies to the \(K_N\) shift to each fixed negative line.
* For \(x=p^{-\sigma}\), the log of a local absolute norm is \(O_M(Nx)\) in the first case and \(O_M(Nx+N^2x^2)\) in the second. This follows from the displayed polynomials, the bound \((1+x)^{DN}+D(N+j)x\) at a marked prime, and dimension bounds on the other inverse factors. At \(x=1/N\) these norms are bounded. Hence at \(p>\max(z,N^{1/\sigma})\) the norm of the difference from 1 is \(O_M((Nx)^{h+1})\), since the first \(h\) degrees vanish. Chebyshev and dyadic summation at the threshold \(N^{1/\sigma}\) give \(O_\sigma(N^{1/\sigma}/\log(2N))\) above the threshold for these primes and the same bound below it by the first estimates, since \(h\sigma<1\). The exceptional factors at \(p\le z\) cost the terms displayed separately.
* The partial fraction coefficients satisfy \(\sum_j|\lambda_j|\le e^{O(R)}\). For \(j>0\), evaluate the numerator at \(-1/x_j\). Use \(|Q(-1/x_j)|\le Q(1)x_j^{-R}\), the factor \(1+1/x_j\) in the denominator, and \(\prod_{1\le l<L,l\ne j}|1-l/j|=(j-1)!(L-1-j)!/j^{L-2}\). This gives at most \(B(1) N^{L-1}/[j!(L-1-j)!]\), exponential in \(R\) by factorial comparison. At \(j=0\) use \(w_R(0)=0\). The lower tail estimate above includes the same Gevrey expenses.

For \(z=(\log Z)^2\) and \(1/2<\sigma<1\), take \(R=o((\log Z)^{2\sigma-1}\log\log Z)\). With fixed \(z\), either range of \(\sigma\) permits \(R=o((\log Z\log\log Z)^\sigma)\). These give \(E=Z^{\sigma+o(1)}\) as an upper estimate. For every fixed \(J\) from [Long, (5)](../../ellipse30/Long.md), choose \(1/2<\sigma<1/2+49/(2J+102)\) in the first range. The error is then uniformly \(o(\sqrt Z\,b^{49})\) on \(b^{2J+98}\le Z\le b^{2J+102}\). For fixed \(z\) the second range even gives \(o(\sqrt Z)\). These estimates apply to replacement errors. They leave the one-sided bound on (1) unresolved. There is no uniformity in increasing \(M\) here.

## A limitation of arbitrary parity toggles

A twist by a quadratic character toggles exactly the singleton classes on which it is negative, when it is applied to the flipped table away from its conductor (squares are unchanged). An arbitrary subset of residue classes does not give a character. Within the finite representation method a unit-modulus trace at all group elements must be a character of dimension one, by evaluating at the identity. Also a trace with negative value at the identity cannot be a nonnegative sum of representation traces. For a product group with dependent arithmetic classes this argument applies to the actual identity as well. It explains why simply interpolating bounded independent signs on many disjoint positive-density classes is unjustified. The regular representation changes the inverse table first and concentrates its singleton coefficients on the identity. It also raises the degree and the coefficient cost. Even perfectly bounded multipliers above do not control the original analytic obstruction.

