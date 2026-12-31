# Sign of the paired whole-norm fold

Written corollary of [Fold31](../fold/README.md). This is a property of the complete logarithmic row at each whole norm, including the unit convention. It does not claim the same sign for separate cutoffs or for corrections involving derivatives of the smoothing.

For an arbitrary cutoff z put \(k_z(d)=\#\{p>z:v_p(d)=1\}\). Let f be a real weight on this count. Define
\[
 D_f(n)=\sum_{dk=n} f(k_z(d))
        \big[b_0(d)a_0(k)-b_1(d)a_1(k)\big]\log k,\qquad
 F(h)=\sum_{j=0}^h(-1)^j{h\choose j}f(j).
\]
Thus \(F(h)=\Delta^h f(0)(-1)^h\). The coefficient extraction of the [joint note](README.md) and linearity give
\[
 D_f(n)=\sum_{\substack{u q=n,\ u\ z-\rm rough\\q\ \rm prime\ power}}
   F(\omega(u))\left[R_0(u)\Lambda_0(q)-R_1(u)\Lambda_1(q)\right].     \tag{1}
\]
The definition of rough means every prime divisor exceeds z, with the unit allowed. No convergence assumption on f is needed since a given n uses only finitely many of its values.

## The exact local ratio

At a prime power \(p^e\Vert u\), \(R_i(p^e)=a_i(p)a_i(p^{e-1})\). At split primes \(R_0(p^e)=2e\). For principal split primes the signed factor equals the mass factor. For turns, \(a_1(p^j)\) has repeating values \(1,-1,0\) as j starts from zero, by its inverse polynomial \(1+T+T^2\). Thus
\[
 \rho_R(p^e)=\frac{R_1(p^e)}{R_0(p^e)}
  =\frac1{2e}\begin{cases}-1&e\equiv1\bmod3,\\
                           1&e\equiv2\bmod3,\\0&3\mid e.\end{cases}
\]
An inert prime in u forces both products to vanish. The prime 23 contributes factor 1 to each row.

For \(q=p^a\) the ratio \(\rho_\Lambda(q)=\Lambda_1(q)/\Lambda_0(q)\) is 1 except at a turn with \(3\nmid a\), where it is \(-1/2\). An inert prime to an odd power gives two zeros. This follows from the actual logarithmic prime-power tables of [EllipseInverse30](../../ellipse-inverse30/EllipseInverse30.lean) and the same baseAt cases as in the joint test.

Discard only terms where the mass product vanishes, since then the signed product vanishes also. If \(t(u)\) counts distinct turn primes of u, the bracket in (1) is exactly
\[
 R_0(u)\Lambda_0(q)\left(1-\rho_\Lambda(q)\prod_{p^e\Vert u}\rho_R(p^e)\right).
\]
If \(t(u)=0\), this is zero or \(3/2\) times the mass product, according to q. If \(t(u)>0\), the relative discrepancy from the mass product is at most \(2^{-t(u)}\), and even at most \(\prod_{p^e\Vert u,\ p\ {\rm turn}}(2e)^{-1}\). Consequently the bracket is always nonnegative. A single positive turn ratio is at most \(1/4\), and a product of two or more non-unit ratios is at most \(1/4\) in modulus. Thus when the bracket is nonzero the exact universal range is
\[
     \boxed{\quad \tfrac34 R_0(u)\Lambda_0(q)\ \le\
       R_0(u)\Lambda_0(q)-R_1(u)\Lambda_1(q)\
        \le\tfrac32 R_0(u)\Lambda_0(q).\quad}                         \tag{2}
\]
The upper endpoint occurs at \(u=1,q=31\) and the lower at \(u=q=31,\ z=23\). Sharing the prime between u and q is permitted. Multiplying any such examples by a squarefree product of further distinct principal primes in u preserves the ratio and permits any prescribed large \(\omega(u)\).

If \(F\ge0\), equation (1) is thus coefficientwise nonnegative. Examples include \(f(j)=x^j\) for every real \(x\le1\), and doubled positive-even f, for which \(F(0)=0\) and \(F(h)=2^h-2\) for \(h\ge1\). Taking \(f(j)=(-1)^k1_{j=k}\) gives \(F(h)={h\choose k}\). Therefore **each complete population at fixed k has sign \((-1)^k\)**, with zero allowed, for all n. This remains true under nonnegative whole-norm weights.

## Exact formula at squarefree norms

Assume \(z\ge23,\ n>1\) squarefree. An inert factor kills all of (1). Two primes at most z also kill all terms. Otherwise write \(h=\omega(n)\), let t count its turn primes, and define \(M(n)=\prod_{p\mid n} a_0(p)\) so the 23 factor contributes 1. Then
\[
 D_f(n)= F(h-1)\,M(n)\big(1-(-1/2)^t\big)
  \begin{cases}
    \log n & n\ \rm rough,\\
    \log p & p\text{ the unique prime of }n\text{ at most }z.
  \end{cases}
\]
Indeed for each allowed q the combined mass product equals \(M(n)\log q\) and the total signed-to-mass ratio is independent of the choice of q. For rough n with all factors split this gives \(2^h F(h-1)(1-(-1/2)^t)\log n\). In particular the doubled even weight first contributes on squarefree rough products with at least three factors and at least one turn.

This calculation does not estimate the original signed long factor after its inner truncations and centering terms. It isolates where any saving has to arise, since in the complete rows all contributions have the same sign among the even singleton populations.

[VerifySign.py](VerifySign.py) reproduces 18,818 paired bracket checks, 103,828 fixed-population sign tests and 56,396 squarefree formula coordinates on the actual tables through 6,000. The [exact counts](SignResult.json) include the endpoint pairs \((2,3),(4,3)\) of mass and discrepancy in units of \(\log31\). The arithmetic tests supplement the written proof.

## The exact population polynomial at a whole norm

Fix \(n>1\), \(h=\omega(n)\). Let U and V be the sums of the brackets of (1) over admissible \(u q=n\), separated according as the prime of q still divides u or has been removed altogether. Both are nonnegative. In the first case \(\omega(u)=h\), in the second \(\omega(u)=h-1\). Write \(A_k(n)=(-1)^k D_{1_{\{k\}}}(n)\). Then
\[
 \boxed{\quad A_k(n)=\binom hk U+\binom{h-1}k V,\qquad
  \sum_{k\ge0}A_k(n)t^k=(1+t)^{h-1}\big(V+(1+t)U\big).\quad}          \tag{3}
\]
This also holds after any common nonnegative weighting of whole norms having the same h, replacing U and V by the weighted totals. If two distinct primes at most z divide n the whole polynomial vanishes. A single such prime forces U to vanish. So does squarefreeness.

When nonzero, this polynomial has all its roots real and at most \(-1\). After normalization at 1 it is the probability generating function of a binomial variable of parameters \(h-1,1/2\) plus an independent Bernoulli variable of parameter \(U/(V+2U)\). In particular \(A_k/\binom hk=U+(1-k/h)V\) for \(0\le k\le h\). It is nonincreasing, and the squared middle term of this normalized sequence exceeds the product of its two neighbors by exactly \(V^2/h^2\). The assertion is stronger than log-concavity. The prime-power test returns upon evaluating (3) at \(-1\), with only the \(h=1\) term V surviving.

## Exactly two against the higher positive-even populations

For \(h\ge2\) the total of the positive-even populations and the contribution from exactly two are
\[
 E=(2^{h-1}-1)U+(2^{h-2}-1)V,\qquad
 A_2=\binom h2 U+\binom{h-1}2 V .
\]
For \(h=1\) both vanish. For \(h=2,3\) the two-prime contribution is all of E. When \(h\ge3,\ E>0\), the share lies in the explicit interval
\[
 r_h\le\frac{A_2}E\le r_{h-1},\qquad
 r_j=\frac{\binom j2}{2^{j-1}-1},\quad j\ge2 .
\]
Indeed it is the weighted average of the two endpoint ratios. We have \(r_2=r_3=1\) and strict decrease thereafter by cross multiplication, since
\((j-1)(2^j-1)-(j+1)(2^{j-1}-1)=(j-3)2^{j-1}+2>0\) for \(j\ge3\). In particular the comparison has three ranges.

* Through \(h=5\), exactly two contributes at least two thirds of E whenever E is positive.
* At \(h=6\), exactly two contributes less than half precisely when \(U>5V\).
* At \(h\ge7\), all the higher positive-even populations together exceed exactly two whenever E is positive, since \(r_6=15/31<1/2\).

These are comparisons for the actual paired complete log rows. They do not transfer without further work to a test that separates the two divisors, or inserts a signed correction after folding.

