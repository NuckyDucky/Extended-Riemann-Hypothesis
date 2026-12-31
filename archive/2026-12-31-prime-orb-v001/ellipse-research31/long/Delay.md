# Moving the upper endpoint of the outer inverse

**Written result.** In the common-denominator formula one can remove the whole outer region \(d\ge Z/Y\) **exactly** by changing the complete kernel before truncation. In [Identity](../gao/Identity.md) with fixed data, this costs \(Z^\sigma Y^{1-\sigma}(\log(2Y))^{O(1)}\) in the auxiliary estimates, for any fixed \(1/3<\sigma<1/2\). Thus \(Y=Z^{1/4-\epsilon}\) is permissible with transfer error smaller than \(\sqrt Z\). With a different finite difference one can take \(Y=Z^{1-a}\) for any fixed \(0<a<1\). The resulting outer support is concentrated near \(Z^a\), and counts factors with multiplicity. The inner table now reaches slightly above \(Z^{1-a}\). These changes do not by themselves establish cancellation.

## The exact delayed kernel

Let \(H\) be the twisted denominator of [Identity](../gao/Identity.md) for fixed M, or simply \(H=F_0 F_1^2\) for \(M=1\). The unramified inverse factor is \((1-T^f)^{6/f}\) at M=1 with \(f=1,2,3\) on principal, inert, turn primes. At 23 it is \((1-T)^3\). For the twisted version the order f becomes the least common multiple with the order modulo M, the dimension is \(6\varphi(M)\), and the local factor is absent at primes dividing M. In all cases the Dirichlet coefficients of H are nonnegative. Use \(N\ge1\) fixed, \(c_N=[H^N]\), \(u_N=[H^{-N}]\). Write
\[
 B=-F'_0/F_0+F'_1/F_1,\qquad \lambda(n)=(\Lambda_0-\Lambda_1)(n),\qquad
 A_Y(s)=B(s)-\sum_{n\le Y}\lambda(n)n^{-s}-\frac{Y^{1-s}}{s-1}.
\]
The compact window W and primitive V are as in [Principal](Principal.md). Throughout \(1\le Y<Ze^{-c}\). Define
\[
 \widehat K_{N,Y}(s)=\widehat W(s)H(s)^N
                  (A_Y(s)-Y^{1-s}P_Y(s)).
\]
Take the polynomial \(P_Y\) to match \(Y^{s-1}A_Y\) at 1 and, if needed, \(1/2\) through the orders in [Identity](../gao/Identity.md), or the smaller orders justified below. Since B has residue 1 at 1, the interpolation target is regular there. Regularity at \(1/2\) was checked by the theta split in Identity. All divisions in \(H^N B\) cancel before any contour shift. In particular the complete kernel is entire in its Mellin variable.

Writing \(\mathcal L=-x\partial_x\), the finite formula is
\[
 K_{N,Y}(x)=\sum_{m\ge1}c_N(m)\left[
   \sum_{n>Y}\lambda(n) W(mnx)
   -Y V(Ymx)-Y(P_Y(\mathcal L) W)(Ymx)\right].                    \tag{1}
\]
So \(K_{N,Y}(x)=0\) for \(x\ge1/Y\). The exact unit relation is
\[
 \sum_du_N(d)K_{N,Y}(d/Z)=T_0(Z)-T_1(Z).
\]
Indeed convolution leaves \(m d=1\). Then all \(n\le Y\) already have \(W(n/Z)=0\), the derivatives vanish, and \(YV(Y/Z)=Z\). This identity uses the entire corrected row. Cutting d before making the change would have no such justification.

The new cutoff retains explicit arithmetic information. At \(x=d/Z\), the first line of (1) needs \(m<Z/(Yd)\) and \(Y<n<Z/d\). With \(d\ge (Z/Y)Z^{-\delta}\), these are \(m<Z^\delta,\ n<Y Z^\delta\). If desired the prime-power table through \(Y Z^\delta\) is computable by the finite inverse recurrences of [EllipseInverse30](../../ellipse-inverse30/README.md). This is a cost in input height, especially when Y is close to Z.

## Uniform bounds and the two interpolation points

Fix all degrees and the modulus here. Write \(L_Y=1+\log Y\). At 1, derivatives of \(Y^{s-1}A_Y\) of any fixed order are \(O(L_Y^C)\). For the polar difference use \((Y^{s-1}-1)/(s-1)\), and for the Dirichlet polynomial use \(0\le\lambda(n)\le 3\log n\). At \(s=1/2\), the normalization \(Y^{s-1}\) is essential. It offsets the \(O(\sqrt{Y}\,L_Y^C)\) bound for the partial Dirichlet series and its derivatives. Thus the polynomial coefficients are \(O(L_Y^C)\) by fixed Hermite interpolation. On any fixed line \(\Re s=\sigma<1\),
\[
 \left|H(s)^N(A_Y(s)-Y^{1-s}P_Y(s))\right|
    \ll (1+|\Im s|)^C Y^{1-\sigma} L_Y^C .
\]
For \(B\) use the products with its denominators cancelled and the vertical bounds of Identity. Consequently for each fixed \(b'>0\)
\[
 |K_{N,Y}(x)|\ll_{b'} Y (Yx)^{b'}L_Y^C.
\]
By \(\sum |u_N(d)|d^{-2}<\infty\), restricting to \(d\ge (Z/Y) Z^{-\delta}\) costs \(O_A(Z^{-A})\) for any fixed A, by choosing \(b'\) sufficiently large depending on A and \(\delta\). The same holds for each of the finitely many coefficient tables below, by absolute convergence at 2.

For the auxiliary multipliers \(v_j(d)=u_N(d)(-j/N)^{k(d)}\) of Identity, \(j<N\), the factorization is \(H^j L_j(2s) C_j^*(s)\) with \(C_j^*\) absolutely convergent to the right of \(1/3\). Multiplying by this auxiliary and shifting to any fixed \(1/3<\sigma<1/2\) is allowed because of the two Hermite conditions. The same argument gives
\[
 \sum_d v_j(d)K_{N,Y}(d/Z)\ll Z^\sigma Y^{1-\sigma} L_Y^C.
\]
Thus for **fixed** \(M,R,z,\delta\), \(N=16R\), and \(w_R\) from Identity,
\[
 T_0(Z)-T_1(Z)
 =\sum_{\substack{(Z/Y)Z^{-\delta}\le d<Z/Y\\ k(d)\ge R}}
      u_N(d) w_R(k(d)) K_{N,Y}(d/Z)
 +O(Z^\sigma Y^{1-\sigma} L_Y^C).                               \tag{2}
\]
For \(Y=Z^\beta\), any fixed \(\beta<1/4\) allows a \(\sigma>1/3\) close enough to \(1/3\) that the exponent is less than \(1/2\). For the actual dip of [Receiver](Receiver.md), one may use \(\beta<(3\theta-1)/2\), \(\theta=1-(J-1)/(2J+98+c^2J)\), by choosing \(\sigma\) close enough to \(1/3\) so \(\sigma+\beta(1-\sigma)<\theta\). This is for fixed z and fixed modulus. The cost of allowing z to grow in the cubic estimate is separate.

## A freely chosen outer scale with multiplicity

Set \(N=1\), fix \(r\ge1\), take only the Taylor condition at 1 through order \(D(r+1)\), \(D=6\varphi(M)\). For every \(1\le j\le r\), the Dirichlet series \(H^{j-1}\) times \(\widehat K_{1,Y}\) is entire. The possible pole at 1 of \(H^j\) has order at most jD, and no independent quotient is continued. Shifting to \(-b'\) shows
\[
 \sum_d [H^{j-1}](d)K_{1,Y}(d/Z)\ll_{b'} Y(Y/Z)^{b'} L_Y^C.
\]
Take \(Y=Z^{1-a}\), any fixed \(0<a<1\). The right side is \(O_A(Z^{-A})\) for each A by a suitable fixed \(b'\). Defining
\[
 U_r=[H^{-1}(1-H)^r],
\]
the binomial expansion and the unit identity give
\[
 \boxed{T_0(Z)-T_1(Z)=
 \sum_{Z^{a-\delta}\le d<Z^a} U_r(d)\,K_{1,Y}(d/Z)
  +O_A(Z^{-A}) .}                                                \tag{3}
\]
Here \(0<\delta<a\). All products are Dirichlet products. For \(M=1\), any d in the support has inert exponents divisible by 2, turn exponents divisible by 3, and
\[
 \sum_{p\ \mathrm{principal}} v_p(d)
 +\sum_{p\ \mathrm{inert}}v_p(d)/2
 +\sum_{p\ \mathrm{turn}}v_p(d)/3
 +v_{23}(d)\ \ge r.
\]
For general M every local order is adjusted as above, so every prime power dividing d exactly is \(1\bmod M\). These constraints follow from writing \((H-1)^r\) as a product of r positive-norm factors exceeding 1. In particular they do not require r distinct primes.

**Sign.** The coefficients of \((-1)^r U_r\) are nonnegative for every \(r\ge2\). Indeed
\(H^{-1}(H-1)^2=H+H^{-1}-2\) has nonnegative coefficients because at each prime the absolute binomial coefficients of \((1-T^f)^g\) are bounded by those of \((1-T^f)^{-g}\). Constants cancel. Multiplication by \((H-1)^{r-2}\) preserves the sign. For \(r=2\), the table \(H+H^{-1}-2\) vanishes at every elementary prime-ideal norm of its Euler description. Its nonnegative nature still leaves the sign-changing kernel to control.

At \(a=1/2\) both the outer and inner inputs are at most \(Z^{1/2+\delta}\), with a single nonnegative coefficient table for even r. This is a different balanced reading from [AggregateLift](../../orb-three29/AggregateLift.md), which uses multiple variables and row-specific poles. At smaller a the outer sum shrinks at the expense of a longer inner sum. The complete transform (3) does not itself prove the desired power saving, and there is no pointwise identification of its terms with the original even population.

## Audit of the common denominator

I independently checked the second-order comparison in [Identity](../gao/Identity.md). At a regular element g with regular trace h, the t-squared coefficient of the modified inverse is \((N^2 h(g)^2-Nh(g^2))/2\). Subtracting the corresponding coefficient of \(H^j\) gives \(((N^2-j^2)h(g)^2-(N+j)h(g^2))/2\). The exterior square of the regular representation has the trace in the source. At \(M=1\) its multiplicities are 1, 4, 5 on the trivial, sign and standard components. The remaining regular multiple is nonnegative for \(0\le j<N\). Hence there is no negative Artin power in the comparison at \(2s\). The cubic bound uses both interpolation points. I checked the order and ramification formulas, partial fraction weight normalization, the coefficient tail bound for \(Q/B\), and the dyadic expenses for fixed M, including the fact that the real parts used there satisfy \(h\sigma<1\) with h the number of interpolation points. The arguments in this note require only fixed degrees.
