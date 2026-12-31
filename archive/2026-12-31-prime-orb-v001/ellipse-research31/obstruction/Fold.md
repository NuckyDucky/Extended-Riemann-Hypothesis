# First sum over factorizations of one norm

Nick Scott's proposed thesis concerns the order of the operations in the long-factor argument. A large term at a prescribed count of prime factors of the inverse can disappear before a single estimate is made. This note records which count can be removed, exactly what takes its place, and the cost of keeping a short calculation. The equations with a compact test are written mathematics. See [Fold31](../fold/Fold31.lean) for the formal arithmetic identities.

## The product and the marker

Use the ordered signed representation numbers of the discriminant \( -23 \) forms, the two coefficients \(a_0=m=(A+2B)/2,\ a_1=a=(A-B)/2\), their Dirichlet inverses \(\mu_i\), and \(\Lambda_i=\mu_i*(a_i\log)\). The unit of convolution is \(\delta_1\). The local polynomial of \(\mu_i\) is \(1-a_i(p)T+\epsilon(p)T^2\), including \(1-T\) at 23.

Write \(k_z(d)=\#\{p>z:v_p(d)=1\}\) and \(u_{i,x}(d)=x^{k_z(d)}\mu_i(d)\), with \(0^0=1\). The real or complex marker \(x\) is placed only on the inverse. Let \(\mathcal R_z\) be the positive integers all of whose prime factors exceed \(z\), including 1. Put
\[
 R_i(e)=\prod_{p^\nu\parallel e}a_i(p)a_i(p^{\nu-1}),\qquad
 L_{i,x}(e)=\mathbf1_{\mathcal R_z}(e)(1-x)^{\omega(e)}R_i(e).
\]
Then the following identities hold coefficient by coefficient.
\[
 \boxed{u_{i,x}*a_i=L_{i,x},\qquad
        u_{i,x}*(a_i\log)= L_{i,x}*\Lambda_i.}                 \tag{1}
\]
At a positive prime power the unmarked inverse convolution is zero. Only the term with exponent one differs, by exactly \((1-x)a_i(p)a_i(p^{\nu-1})\) if \(p>z\), and zero otherwise. Multiplicativity proves the first assertion. For the second, \(a_i*\Lambda_i=a_i\log\) gives associativity. In particular the exponent in \(1-x\) counts **every distinct prime of the intermediate product e**, including those with high valuation. It does not count the singleton primes of e. A large inert square vanishes in \(L\), even though its inverse coefficient is \(-1\). It can still occur in the \(\Lambda\) factor.

Here is the complete local table. The pair in the right column gives \((\Lambda_0,\Lambda_1)(p^\nu)/\log p\).

| Prime | \((a_0(p),a_1(p))\) | Positive power \(\nu\) |
|---|---|---|
| Principal split | \(2,2\) | \(2,2\) |
| Turn | \(2,-1\) | \(2,-1\) if \(3\nmid\nu\), \(2,2\) otherwise |
| Inert | \(0,0\) | \(0,0\) for odd \(\nu\), \(2,2\) for even \(\nu\) |
| 23 | \(1,1\) | \(1,1\) |

The table follows by taking the formal logarithmic derivative of each reciprocal quadratic, with the linear factor at 23. The coefficient of \(\log p\) is a sum of two powers of reciprocal roots except at 23, where it is one. It proves support on prime powers. The Lean suppliers are [EllipseInverse30](../../ellipse-inverse30/EllipseInverse30.lean) and [EllipseComposite](../../../L37/revision-work/verification/liu-cylinder/research/hankel/EllipseComposite.lean).

## Exactly what survives at one n

Write \(j=\#\{p>z:p\mid n\}\) and \(h=\#\{p\le z:p\mid n\}\). The logarithmic part of the marked reading at \(n>1\) is
\[
 \sum_{p^\nu\parallel n}\sum_{\ell=1}^{\nu}
      L_{i,x}(n/p^\ell)\Lambda_i(p^\ell).                         \tag{2}
\]
If \(h\ge2\) this is zero for every marker. If \(h=1\), only removal of the whole small prime power is allowed and the result is a multiple of \((1-x)^j\). If \(h=0\) there are only two possible degrees in \(y=1-x\), namely \(j-1\) and \(j\). More precisely, for \(n>1\) rough, (2) equals
\[
 y^{j-1}\sum_{p^\nu\parallel n}\Lambda_i(p^\nu) R_i(n/p^\nu)
       + y^j R_i(n)\log(n/\operatorname{rad} n).                 \tag{3}
\]
To check the second term at \(p^\nu\), sum over \(1\le\ell<\nu\) and use
\(a_i(p)\,(a_i*\Lambda_i)(p^{\nu-1})=a_i(p)a_i(p^{\nu-1})(\nu-1)\log p\).
No division by a possibly vanishing local factor is needed.

At \(x=1\) the two rows of the full logarithmic reading vanish separately at every product with two distinct prime divisors. Every correction with no logarithm of the inner factor vanishes too for \(n>1\). The cancellation is valid under an arbitrary multiplier of **the whole n**. We cannot insert a separate multiplier for d or a cutoff on r in this statement.

For example take \(z=23\), \(n=29\cdot31\cdot59=53041\). The first two primes are turns and 59 is principal. For the logarithmic difference the polynomial in x is
\[
 (8-2)\log(53041)(1-x)^2 .
\]
In units of \(\log(53041)\) the three populations of d have weights \(6,-12,6\). The positive-even population alone has weight 6. The entire logarithmic difference is zero. At \(n=31^2\) it is \(3(2-x)\log31\), which at 1 leaves \(3\log31\). At \(31^3\) the unmarked reading vanishes, and at any positive power of 23 the rows agree.

## Restoring the real mass correction

Keep the exact \(W,V,\beta,R,C_0,K_i\) of [Long](../../ellipse30/Long.md). Define
\[
 C(t)=(C_0/R)W(t)-V(t)+\beta(tW'(t)+W(t)),\qquad
 D_i(X)=\sum_n \Lambda_i(n)W(n/X)+[i=0]C(1/X).
\]
Here \(D_i(X)=T_i(X)\) for \(X>e^c\), and it is zero for \(X\le1\). The small arguments in between must retain the displayed correction. The complete identity for all positive Z is
\[
 \boxed{\sum_d u_{i,x}(d)K_i(d/Z)=
      \sum_{e\le Z} L_{i,x}(e)D_i(Z/e).}                         \tag{4}
\]
Expand at \(n=dr\), apply (1), then sum the logarithmic part over \(n=e p^\ell\). All sums are finite. In the unmarked case the term at the unit in the mass correction equals \(-Z\) once \(Z>e^c\). It is essential.

For \(k\ge0\), taking \([x^k]\) on the right of (4) gives the multiplier \((-1)^k\binom{\omega(e)}kR_i(e)\) restricted to rough e. The combination at \(1,-1,0\) with weights \(1,1,-2\) doubles precisely the strictly positive even inverse counts. The resulting multiplier is
\[
 {\bf1}_{e>1}{\bf1}_{\mathcal R_z}(e)
        (2^{\omega(e)}-2)R_i(e).                                \tag{5}
\]
It kills all single-prime e as well as the unit. In particular **the old positive even expression by itself does not vanish at composites**. Reintroducing the two previously estimated complete expressions changes it by \(O_W(Z^{1/2+o(1)})\) at \(z=\log^2 Z\) by [Long (3)–(4)](../../ellipse30/Long.md). This is the precise price for returning to \(x=1\). Restoring \(d<Z^{1-\delta}\) first has error \(O_{A,W,\delta}(Z^{-A})\) by the decay of each complete \(K_i\). Termwise restoration after imposing an arbitrary extra label on \(n\) is unjustified.

This resolves the apparent contradiction with the [fixed-population asymptotics](Population.md). At the receiver precision one may replace the *entire* even sum by the full unit-marked reading. No fixed even initial segment can be bounded at that precision in isolation. Formula (4) with \(x=1\) returns the prime-power reading. By itself it gives no bound on that reading.

## What the short calculation may forget

For a fixed compact Gevrey-\(q\) bump with \(q>1\), the [stationary theorem](../long/Stationary.md) gives a second computation. Let \(H=C\lceil\log_2 Z\rceil^{2q}\), rounding up, and use the two finite tables in that theorem. Their logarithmic derivatives have coefficients \(\ell_i\) supported on integers with all prime factors below \(2H\). For every prescribed A, increasing C gives
\[
 \sum_n(\ell_0-\ell_1)(n)W(n/Z)
   =\sum_n(\Lambda_0-\Lambda_1)(n)W(n/Z)+O_A(Z^{-A}).             \tag{6}
\]
This uses the same fixed bump on both sides. For each fixed shell parameter J choose
\(2<2q<\kappa<2+98/(J+2)\), and take \(z=(\log Z)^\kappa\). Then \(2H<z\) eventually, and this z is still permitted in [Long](../../ellipse30/Long.md). The comparison with the original \(\log^2 Z\) cutoff goes through the common full reading. Alternatively take \(z=2H\) just to test marker stability.

Apply the multiplier \(\mathbf1_{k_z(n)=1}\) **to the output n** of the two calculations. On the left the result is identically zero. On the right it keeps every large first power and loses at most \(O_W(\sqrt Z)\) by the prime-power table and Chebyshev. The first-power sum is \(Z+o(Z)\) by the ordinary prime number theorem for these two Euler products, obtainable from the shrinking-strip proof in [Population](Population.md). Thus (6) is accurate to arbitrary inverse powers for the requested smooth reading and wrong by \(Z+o(Z)\) for the marked reading. Neither computation has to recover the other's individual labels.

A second obstruction is quantitative. The number of available smooth n up to Z is at most \(Z^{1-1/(2q)+o(1)}\) by Rankin at \(\sigma=1-1/(2q)\) and \(\sum_{p\le2H}p^{-\sigma}\ll H^{1-\sigma}/\log H\). For \(W\ge0\) the weighted Cauchy inequality and (6) force
\[
 \sum_n(\ell_0(n)-\ell_1(n))^2W(n/Z)\ \ge Z^{1+1/(2q)-o(1)}.
\]
The real prime-power table gives only \(O_W(Z\log Z)\) for the corresponding original sum of squares. Replacing the coefficients first and forming a quaternion area afterward at each n therefore fails by a power of Z. The valid route is to form the area at the original product and **linearize it arithmetically before shortening**. See [Area](Area.md). The separate [compact contour algorithm](../tools/Compact.md) dispenses even with the smooth-integer enumeration.

The unresolved estimate is the centered, one-sided bound for the full coupled reading, uniformly on the prescribed shells. This is distinct from computing it, detecting individual turn powers, and proving that many large pieces disappear.
