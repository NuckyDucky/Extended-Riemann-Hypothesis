# Uniform harmonic bounds with arbitrary modulus

Written refinement of [the elementary integral equation](Endpoint.md) and [the moment argument](../cube/Residual.md). Put \(u=|b|\), \(\alpha=2/3\), \(L=\log D\), \(D\ge3\). For **every** positive integer \(c\) set
\[
 f_c(n)=u(n)/\gcd(c,n^2),\quad H_c(D)=\sum_{n\le D}f_c(n)/n,\quad
 U_{cp}(T)=1+f_c(p)T+f_c(p^2)T^2,\quad
 W_c(D)=\prod_{p\le D}U_{cp}(1/p).
\]
These are multiplicative coefficients. Write \(K=\lim_{s\downarrow0}s^\alpha D_u(1+s)>0\), so the leading constant of \(H_1\) is \(K/\Gamma(1+\alpha)\). Only the elementary Mertens estimate
\[
 \sum_{p\le x}u(p)\log p/p=\alpha\log x+O(1)
\]
and the preceding local table and harmonic constant are needed. No quantitative prime theorem is used.

## An estimate uniform over every modulus

Let \((N_p)_{p\le D}\) be independent Poisson variables of means \(f_c(p)/p\). Put
\[
 Y=\sum_{p\le D}\frac{\log p}{L}N_p,\qquad F_c(t)=\Pr(Y\le t).
\]
The distribution depends on D. Then, with absolute error constants,
\[
 \boxed{\displaystyle H_c(D)=W_c(D)\big[F_c(1)+O(1/L)\big].} \tag{1}
\]
In particular the following two constants are simultaneously optimal as bounds uniform in c:
\[
 \boxed{\displaystyle
 \frac{e^{-\gamma\alpha}}{\Gamma(1+\alpha)}-O(1/L)
 \ \le\ \frac{H_c(D)}{W_c(D)}\ \le\ 1.} \tag{2}
\]
Here \(\gamma=-\int_0^\infty e^{-t}\log t\,dt\) is Euler's constant. The upper bound in (2) is exact by positivity. In (1) the error is also relative \(O(1/L)\), since \(F_c(1)\) is uniformly bounded below for large D. Neither bound includes primes \(p>D\), irrespective of their multiplicity in c.

**Interval control.** Put \(x_p=\log p/L\), and \(\nu=\sum_{p\le D}x_p f_c(p)p^{-1}\delta_{x_p}\). For any interval \(I\) the Mertens bound and \(0\le f_c(p)\le u(p)\) imply
\(\nu(I)\le \alpha|I|+O(1/L)\), counting either endpoint. This follows by subtracting prefixes in the logarithmic coordinate and bounding an individual endpoint atom by \(O(1/L)\). For \(I\subset[1/2,\infty)\),
\[
 \tfrac12\Pr(Y\in I)\le\mathbb E[Y\,1_{Y\in I}]
   =\int\Pr(Y+x\in I)\,d\nu(x)
   =\mathbb E\,\nu(I-Y)\ll |I|+1/L.
\]
The first equality follows by shifting a Poisson index, using \(k\Pr(N=k)=\mathbb E[N]\Pr(N=k-1)\). The interval bound holds even when Y has atoms. Thus for every \(s\ge0\),
\[
 |F_c(1-s)-F_c(1)|\ll s+1/L,
\]
using the trivial bound when \(s>1/2\).

**Residual factor.** Restrict to primes \(p\le D\) and define multiplicative signed residual coefficients R by
\[
 R_p(T)=U_{cp}(T)\exp(-f_c(p)T).
\]
Its constant coefficient is 1 and its linear coefficient is zero. Uniformly in p and c, for \(0\le T\le1/2\), both \(\sum_{k\ge2}|R_p(k)|T^k\) and \(\sum_{k\ge2} k|R_p(k)|T^k\) are \(O(T^2)\), by coefficient comparison in degrees \(\ge2\) with \((1+2T+T^2)e^{2T}\). Consequently
\[
 \sum_r |R(r)|(1+\log r)/r \ll 1,\qquad
 \prod_{p\le D}R_p(1/p)\asymp1.
\]
For the first bound expand \(\log r\) over its prime powers and use convergence of \(\sum_p(\log p)/p^2\). For the second each local value is positive, its logarithm is \(O(1/p^2)\) by the local formula, and the constants are uniform.

Factoring off the exponential series now gives
\[
 H_c(D)=\exp\left(\sum_{p\le D} f_c(p)/p\right)
 \sum_r\frac{R(r)}r\,F_c\left(1-\frac{\log r}{L}\right).
\]
The sum over r is unrestricted on the selected primes. The exponential terms normalized at \(1/p\) are exactly the stated Poisson probabilities. By interval control, replacing the CDF by \(F_c(1)\) costs \(O(1/L)\) inside the sum. Dividing by the uniformly positive residual product proves (1).

**Optimal constants.** Since every Poisson mean decreases under the gcd weight, independent thinning gives \(F_c(1)\ge F_1(1)\). For a direct coupling add independent Poisson variables of means \((u(p)-f_c(p))/p\), obtaining the unmodified means. Moreover \(F_1(1)\ge1-\mathbb E Y_1\ge1-\alpha-O(1/L)\). To identify its exact limit, partial summation of Mertens gives for \(v\ge1\)
\[
 P(v)=\sum_{p\le e^v}u(p)/p=\alpha\log v+A+O(1/v).
\]
The constant exists because integrating the bounded Mertens error against \(dv/v^2\) gives a convergent integral with tail \(O(1/v)\). Write \(B=\sum_p(\log U_{1p}(1/p)-u(p)/p)\), absolutely convergent with tail \(O(1/D)\) after D. Then \(W_1(D)=e^{A+B}L^\alpha(1+O(1/L))\). To identify \(A+B\), for \(s\downarrow0\) use
\[
 \log D_u(1+s)=B+o(1)+s\int_0^\infty P(v)e^{-sv}\,dv
 =\alpha\log(1/s)+A+B-\alpha\gamma+o(1).
\]
This follows by dominated convergence on the absolutely summable nonlinear terms, then substitution \(t=sv\) on the logarithmic main term. Therefore \(e^{A+B}=K e^{\alpha\gamma}\). Combining (1) with the integral-equation estimate for \(H_1(D)\) yields
\[
 F_1(1)=e^{-\alpha\gamma}/\Gamma(1+\alpha)+O(1/L).
\]
This gives the lower bound in (2), attained asymptotically by \(c=1\). For the upper endpoint take c divisible by each prime through D. Then \(\mathbb E Y\ll L^{-1}\sum_p(\log p)/p^2\ll1/L\), so (1) and Markov's inequality give a ratio tending to one.

## An explicit relative rate for moduli with small prime influence

Define
\[
 E_c=1+\sum_{p\mid c}\frac{u(p)\log p}{p},
 \qquad J(c)=\prod_{p\mid c}\frac{U_{cp}(1/p)}{U_{1p}(1/p)}.
\]
Then uniformly when \(L\ge C E_c\) for a sufficiently large absolute C,
\[
 H_c(D)=\frac{K J(c)}{\Gamma(1+\alpha)}L^\alpha
          \left(1+O(E_c/L)\right). \tag{3}
\]
This includes arbitrary sequences with \(E_c=o(L)\). In particular \(E_c\ll 1+\log\log(3c)\) by splitting at \(y=\max(2,\log(3c))\), using Mertens below y and \(\sum_{p\mid c,p>y}(\log p)/p\le (\log c)/y\). Inert primes have zero first-order influence even for a modulus containing many such primes.

To check (3), for \(p\mid c\) the local polynomial has form \(1+aT+bT^2\) with \(0\le a\le2/p\le1,\ 0\le b\le1/p\). In \((1+\lambda_1 T)(1+\lambda_2 T)\), nonreal \(\lambda_i\) have modulus \(\sqrt b\), and real ones are nonnegative with sum \(a\). In either case \(|\lambda_i|\le1\). The unmodified local factors also have this property. Consequently the logarithmic derivative coefficients at \(p^k\), \(k\ge2\), have modulus at most \(2\log p\) for all c. The first prime terms change the Mertens estimate by \(O(E_c)\), uniformly at every cutoff. In the notation of the [integral equation](Endpoint.md), with \(H(t)=H_c(e^t)\), \(I(t)=\int_0^t H(v)\,dv\), one obtains
\[
 tH(t)=(1+\alpha) I(t)+O(E_c H(t)).
\]
For \(t\ge C E_c\), division gives \(H/I=(1+\alpha)/t+O(E_c/t^2)\). Integrating the logarithmic derivative of \(I(t)t^{-1-\alpha}\) from t to infinity costs \(O(E_c/t)\). At infinity for each fixed c the constant is identified by the same real-axis limit as for \(u\), multiplied by the finite ratio \(J(c)\). The error preceding that identification is uniform, which proves (3).

## Application

For the squarefree-ideal sum in [Review §3](../../digest31-review/Review.md), take \(D=\lfloor\sqrt X\rfloor\). The periodic estimate gives the multiplier \(H_c(D)\) on \(c\sqrt X\). Equations (1)–(3) evaluate the **absolute multiplier**, leaving open cancellations among the individual inner sums. They do not give a matching lower bound on the signed quantity.


## A direct finite comparison

One can improve (2) to the exact finite sandwich
\[
 \frac{H_1(D)}{W_1(D)} \le \frac{H_c(D)}{W_c(D)} \le
 \frac{H_{c_*}(D)}{W_{c_*}(D)}\le1,\qquad
 c_*=\prod_{p\le D}p^4 .
\]
More generally \(H_c/W_c\) is nondecreasing under divisibility of c. Indeed it is the probability that the product of independent prime powers is at most D when the local exponent k has weights \(u(p^k)p^{-k}/\gcd(c,p^{2k})\) on \(\{0,1,2\}\), normalized locally. Replacing c by a multiple multiplies each such weight by a positive nonincreasing function of k. For any nonincreasing function g on the same support, its expectation cannot decrease, since the covariance with the multiplier is half the mean of products of the two differences on an independent pair. Apply this to the indicator of the product cutoff conditional on all other variables. Iterate over the primes. Finally exponents of c above four and primes above D can be removed without changing the probabilities. The two finite endpoints are attained. The Poisson approximation in (1) independently describes the interior values with an error uniform in c.

[ReviewCheck.py](ReviewCheck.py) and [its output](ReviewCheck.json) give numerical diagnostics for twelve cutoff/modulus pairs, together with exact rational checks of the positivity input and the saddle expansion through third order. At \(D=10000\), the ratios \(H_c/W_c\) for c equal to 1, 60, the primorial through 100 and the primorial through D were about 0.8117, 0.8429, 0.8991 and 0.99994. The asymptotically optimal lower constant is approximately 0.753900.

