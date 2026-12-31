# Fixed positive coefficients by successive squaring

Written proof, 31 December 2026. This strengthens [Balanced](../long/Balanced.md) in one direction. The exterior weights can be fixed, positive and bounded after division by a fixed power per prime. The first exterior can even be confined to the positive **even** populations. There is a price. Alongside the main sum there are finitely many companion sums with inputs \(d^2,d^4,d^8,\ldots\), where each \(d\) is itself squarefree with the same prime restrictions. Each surviving interior discrepancy still requires a signed bound.

## The statement

Use the compact smooth normalized W, log support parameter c, and \(T=T_0-T_1\) of [Long](../../ellipse30/Long.md). Fix integers \(M,R\ge1\), put \(D=6\varphi(M), N=16R\), and take a fixed \(0<\sigma<1\) with \(1/\sigma\) nonintegral. Let
\[
 L=\min\{j:2^j\sigma>1\}.
\]
Choose z fixed, larger than 23, all primes dividing M and \((ND)^{1/\sigma}\). Mark the principal split primes \(p>z\) with \(p\equiv1\bmod M\). Set \(Y=\sqrt Z\).

There is an explicit finite family of terms indexed by t. With each term associate \(a_t\in\{1,2,4,\ldots,2^{L-1}\}\), an integer \(N_t\ge16R\), a nonnegative interior table \(c_t(m)\) supported on the semigroup of the marked primes and a real weight \(w_t(h)\). Then
\[
 T(Z)=
 \sum_t\ \sum_{\substack{d^{a_t}<Y,\ d\ {\rm squarefree}\\
                p\mid d\Rightarrow p\ {\rm marked}\\h=\omega(d)\ge R}}
 (DN_t)^h w_t(h)\,\mathcal B_t(d^{a_t},Z)
 +O\big(Z^{(1+\sigma)/2}(1+\log Z)^C\big).                       \tag{1}
\]
The sole term at \(a_t=1\) has \(N_t=N\). Its weight vanishes for odd h and lies between two fixed positive constants for even \(h\ge R\). Each other weight lies between two fixed positive constants throughout \(h\ge R\). All tables, weights, exponents, constants and the number of terms are independent of Z. Choosing \(\sigma<2\epsilon\) yields \(O_\epsilon(Z^{1/2+\epsilon})\) with all other parameters fixed accordingly.

Write \(\lambda=\Lambda_0-\Lambda_1\), \(B=-F'_0/F_0+F'_1/F_1\). Use one common polynomial \(P_v\) and \(J_v=V+P_v(-x\partial_x)W\) as in [Balanced](../long/Balanced.md), enlarging the fixed interpolation orders below. For \(u=d^{a_t}\) the signed expression is
\[
 \mathcal B_t(u,Z)=
 \sum_{m<Y}c_t(m)\left[
   -\sum_{Y/u<n\le Y}\lambda(n)W(umn/Z)
   -YJ_Y(um/Y)+\frac Yu J_{Y/u}(m/Y)
 \right].
\]
Only the finite variable arithmetic tables through Y and fixed Taylor data are required. Computing each term in the sum need not be fast.

## Positive expansions and a residual at twice the exponent

For \(a=2^l\), \(n\ge1\) put
\[
 G_{a,n}=\prod_{p\ {\rm marked}}(1-nDp^{-as})^{-1},\qquad
 S_{a,j}=\prod_{p\ {\rm marked}}(1+jDp^{-as}).
\]
These series are initially used far to the right. For \(j>0\),
\[
 S_{a,-j}=G_{a,j}^{-1},\qquad
 S_{a,j}=G_{a,j} S_{2a,-Dj^2}.                                    \tag{2}
\]
The second identity is the same local square dilation as in the ideal calculation, applied here to a linear factor. It passes a signed exterior to twice the previous exponent. This avoids shifting through the reciprocal factor at the new exponent.

Here is the numerical interpolation used below. Given an integer \(n\ge16R\), take
\[
 j_0=0,\quad j_i=\left\lfloor n(R+i)/(2R)\right\rfloor
 \ (1\le i\le R),\quad x_i=j_i/n,\quad
 b_i=\prod_{\nu\ne i}(x_i-x_\nu)^{-1}.
\]
The nodes are distinct in \([0,1]\), with \(x_R=1\). Use \(0^0=1\). With \(B_h=\sum_{i=0}^R b_i x_i^h\), partial fractions or Lagrange interpolation gives
\[
 \sum_{h\ge0}B_h t^h={t^R\over\prod_i(1-x_i t)},\qquad
 B_h=0\ (h<R),\qquad 1\le B_h\le b_R\ (h\ge R).
\]
Indeed \(B_h\) for \(h\ge R\) sums coefficients of \(\prod_{i<R}(1-x_it)^{-1}\) through degree \(h-R\).

Start with \(G_{1,N}S_{1,-N}=1\). In the exterior \(S_{1,-N}\) add \(S_{1,N}\) and the terms \((b_i/b_R)(S_{1,j_i}+S_{1,-j_i})\) for \(i<R\). The resulting exterior on squarefree marked d is
\[
 (ND)^h(1+(-1)^h) B_h/b_R.
\]
Its interior is \(G_{1,N}\). The lower nodes with \(i<R\) will be paid for by contour shifts. The remaining correction is
\[
 -G_{1,N}S_{1,N}=-G_{1,N}^2 S_{2,-DN^2}.
\]
This is the first residual. There is no assumption that this correction is small.

In general a residual has the form \(\alpha C(s)S_{a,-n}\) with \(a\ge2\), \(\alpha\ne0\) real and C a product of positive G factors divisible by \(G_{1,N}^2\). Stop whenever \(a\sigma>1\). Otherwise form \(j_i,x_i,b_i\) for this n. Let \(\ell_i\) be the Lagrange basis for the first R nodes only, \(i<R\), put \(u_i=-\alpha \ell_i(-1)\) for \(i<R\), \(u_R=0\), and
\[
 A=1+|\alpha|+\sum_{i<R}|u_i|,\qquad r_i=u_i+A b_i.
\]
Add \(\sum_{i=0}^R r_i S_{a,j_i}\) to the exterior \(\alpha S_{a,-n}\). Its new weight after extracting \((nD)^h\) is
\[
 w(h)=\alpha(-1)^h+\sum_{i<R}u_i x_i^h+A B_h .
\]
It is zero for \(h<R\) by interpolation and belongs to \([1,A(1+b_R)]\) for \(h\ge R\). This gives one displayed term, with \(c_t=[C]\), \(a_t=a\), \(N_t=n\). Pay for the zero-node correction \(-r_0C\) by shifting. For \(i\ge1\) restore the others using (2), making the child
\[
 -r_i C(s)G_{a,j_i}S_{2a,-Dj_i^2}.
\]
Drop zero children. Each child has \(n'=Dj_i^2\ge16R\) since \(j_i\ge n/2\), and \(Dn'\le(Dn)^2\). Inductively \(Dn\le(DN)^a\). There are at most \(1+\sum_{l=1}^{L-1}R^{l-1}\) displayed terms. No limit in the number of steps is taken.

## Shifts and supports

The continuation in [AllOrders](AllOrders.md) applies to each \(G_{a,j}\) with \(a\sigma<1\) here. Its condition on the deleted primes holds by \(jD\le(ND)^a\). The irreducible factors occur at integer multiples of s, with nonnegative integral multiplicities. A \(G_{1,N}\) factor supplies both denominators of B before shifting.

For the first-level lower nodes it remains to justify \(G_{1,N} S_{1,j}\) for every integer \(-N<j<N\). Formula (4) in AllOrders still gives the virtual characters. At \(m=1\) they are \((N+j)\mathcal R\). At \(m=2\) the formula
\[
 (N+j)\big(\wedge^2\mathcal R\ \oplus\
            (D(N-j-1)/2)\mathcal R\big)
\]
is valid for signed j as well. For \(m\ge3\) the first divisor term of m times the multiplicity of an irreducible of dimension v is at least
\(v(ND)^m/(DN)\), since \(N^m- |j|^m\ge N^{m-1}\). The other terms are bounded together by \(2v (ND)^{\lfloor m/2\rfloor}/(1-1/(ND))\), strictly smaller. The continuation and cancellation of both denominators therefore hold. At the stopping level \(S_{a,-n}\) is absolutely convergent on an open neighborhood of \(\Re s\ge\sigma\), since \(a\sigma>1\). Thus every discarded product has the required continuation after removing the denominators of B.

For every interior and discarded product take a common Hermite polynomial \(P_v\) as in AllOrders at \(s=1/k,\ 1\le k\le\lfloor1/\sigma\rfloor\), through at least the sum of the pole-order bounds for the finitely many products. The estimates there apply verbatim to each. More explicitly set
\[
 \Phi_v(s)=\widehat W(s)
 \left(B(s)-\sum_{n\le v}\lambda(n)n^{-s}
           -v^{1-s}\big(1/(s-1)+P_v(s)\big)\right).
\]
Multiplication by \(\Phi_Y(s) Z^s\) and inversion on the original line sends 1 to T for large Z. It sends every discarded product to \(O(Z^\sigma Y^{1-\sigma}(1+\log Y)^C)\) by shifting to \(\sigma\). This proves the first-delay formula. Likewise the kernel with transform \(C(s)\Phi_v(s)\) satisfies
\[
 |K_{t,v}(x)|\ll x^{-\sigma}v^{1-\sigma}(1+\log v)^C,\qquad
 K_{t,v}(x)=0\quad(x\ge1/v),
\]
where for the first term \(C=G_{1,N}\). The coefficients of each interior are nonnegative by construction.

As in Balanced, subtract \(K_{t,Y/u}(u/Z)\) individually from \(K_{t,Y}(u/Z)\). Each subtraction costs \(O(Z^\sigma Y^{1-\sigma}(1+\log Y)^C/u)\). Summing the exterior weights divided by \(u=d^a\) costs a fixed power of \(\log Y\) at \(a=1\) and a constant at \(a\ge2\), by comparison with \(\prod_{p\le Y}(1+DN_t/p^a)\). Expanding the kernel difference gives precisely the bracket in (1). In particular its surviving n satisfy \(n>Y/u\), forcing \(m<Y\). This proves the formula.

At fixed R the growth in \(Z\) of the positive multiplier used at the end of Balanced has disappeared. The extra square dilations now carry part of the signed problem. In particular discarding the first square correction by shifting a quotient on its own would reintroduce an unjustified reciprocal estimate.

## Smaller multiplicity, with optimality in the integer-node method

In (1) the first multiplicity \(N=16R\) can be reduced to
\[
                       N=\lceil R/2\rceil.
\]
Use this smaller value also in the lower threshold for z. Replace the assertion \(N_t\ge16R\) by this equality at the first term and \(N_t\ge2R\) on the later terms.

Indeed use \(j_i=i,\ 0\le i\le N\) at the first term and form the interpolation coefficients \(b_i\) on the **squared** nodes \(x_i=(i/N)^2\) instead. Add the same paired nodes. For odd h the result is zero. For even h the weight is \(2B_{h/2}/b_N\), vanishing for \(h<2N\) and between \(2/b_N\) and 2 thereafter. The continuation proof for the first lower nodes includes \(N=1,j=0\). The degree-two expression there is just the exterior square, and the higher-degree dominance uses \(DN\ge6\). At all subsequent stages use the original unsquared R-node prescription plus the endpoint. Now \(DN^2\ge 2R\), which suffices for the required distinct floors. Also \(j_i\ge n/2\) for all positive nodes, giving \(Dj_i^2\ge 2R\) inductively. The growth bounds, delayed support and final error are unchanged.

There is a sharp elementary obstruction for a linear combination of the first-level integer nodes \(S_{1,j}\), \(-N\le j\le N\), with the coefficient of \(S_{1,-N}\) fixed at 1. Vanishing at every odd h forces the \(+j,-j\) coefficients to match for all nonzero j, by the Vandermonde matrix on \(j^2,\ j=1,\ldots,N\), using odd h through \(2N-1\). If \(2N<R\), vanishing also at \(h=0,2,\ldots,2N\) forces all the paired coefficients and the zero node to vanish by the next Vandermonde matrix. Thus no smaller N works in this precise scheme. This does not rule out other denominator constructions.

## The character overlap at 23

For \(23\mid M\) there is a further exact reduction from \(D=6\varphi(M)\) to \(D=3\varphi(M)\) everywhere in (1) and its proof. The marking condition is unchanged. Work with
\[
 \Gamma=\{(g,r)\in S_3\times(\mathbb Z/M)^\times:
                       \operatorname{sgn}(g)=\varepsilon(r)\}.
\]
All arithmetic labels at \(p\nmid M\) are in this group by the local tables. The group has index two. Pick one character \(\chi\) in each pair \(\{\chi,\chi\varepsilon\}\) modulo M, including the trivial character for its pair. The adjusted H is
\[
                  \prod_{\chi\ {\rm chosen}} F_{0,\chi} F_{1,\chi}^2.
\]
Here \(F_{0,\chi}=L(\chi)L(\chi\varepsilon)\), with the same omissions at primes dividing M. The regular character of \(\Gamma\) gives exactly H. Indeed the one-dimensional characters of the product group pair under twisting by \(\operatorname{sgn}\otimes\varepsilon\), as do the twisted standard representations. There are no fixed points, since the Dirichlet component changes. For irreducibles V,U of the product group, the inner product of their restrictions is
\[
       \langle V,U\rangle+\langle V,U\otimes
                                  (\operatorname{sgn}\otimes\varepsilon)\rangle
\]
by the indicator of \(\Gamma\). Hence each pair contributes one irreducible and the dimension squares sum to the group order. The twisted standard factors are \(F_{1,\chi}\), each occurring twice in the regular product. The trivial pair still supplies both original ellipse denominators up to entire finite inverse Euler factors. All continuation arguments now apply with the smaller even D. No distribution assertion about which pairs of arithmetic labels occur was used.

In either group the regular representation has the smallest possible dimension among nonzero representations whose trace vanishes off the identity. The trivial multiplicity would otherwise be the nonintegral number \(\dim(V)/|\Gamma|\) strictly between 0 and 1. This is a statement for the chosen full group and trace condition, not a lower bound against all uses of the arithmetic data.

## Checks

[VerifyTower.py](VerifyTower.py) expands independent monomials in five labelled primes over the rationals. It restores every discarded term before the comparison. [The results](TowerResult.json) include 15,301 coefficients over ten parameter choices and 2,346 population checks through h equal to 45. This checks the formal decomposition, signs, repeated factors, both interpolation recipes and the stopping convention. The analytic shift and uniformity in Z are outside this finite test. The author of Balanced independently checked the branch signs, repeated zero node, growth inequalities, negative first-level parameters and stopping condition including \(L=1\), as well as the smaller multiplicity and index-two character restriction.

