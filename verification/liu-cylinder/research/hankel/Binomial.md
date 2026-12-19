# One binomial average of squared prime readings

*Nick Scott · 19 December 2026*

Here is a way to replace the unbounded search over polynomial coefficient boxes by **one nonnegative number at each stage**. The same arithmetic input works for every number field. It uses eight consecutive Laguerre polynomials on the log-prime axis. The coefficients in order are
$$
 4,\quad24,\quad49,\quad29,\quad-29,\quad-49,\quad-24,\quad-4.
$$
The two halves are the forward and reverse readings. The signs come from the [pole-removing difference](Spectrum.md).

The result is an equivalence. The arithmetic upper estimate at arbitrarily large stages is the open problem. I use the ordinary functional equation, the order-one product and absolute convergence on the right. I use no assumed zero locations, tensor inequality or spectral height inequality.

## 1. The arithmetic question

For a number field $K$ of signature $(r_1,r_2)$ put
$$
 \Psi_K=\sum_{\mathfrak q,\ k\ge1}\log N\mathfrak q\ \delta_{k\log N\mathfrak q},
 \qquad
 g_K(t)=\frac{r_1}{1-e^{-2t}}+\frac{r_2}{1-e^{-t}}-1-e^t.
$$
Here $\mathfrak q$ runs over prime ideals. The centered reading of an interval in the cylinder uses $e^{-t/2}(d\Psi_K+g_K(t)\,dt)$. For the splitting field of $X^3-X-1$ the signature is $(0,3)$. Its arithmetic weights are especially simple. For $p\ne23$ put $f$ equal to the order of its Frobenius in $S_3$. There is weight $6\log p$ at $t=kf\log p$ for each $k\ge1$. At 23 there is weight $3\log23$ at all positive multiples of $\log23$. Thus the measurement includes ramification and all prime powers. The identity, transposition and three-cycle classes have $f=1,2,3$ respectively.

Let $d_0,\ldots,d_7$ be the eight integers above, $L_m(x)=\sum_{l=0}^m\binom ml(-x)^l/l!$, and
$$
 P_j(x)=\sum_{r=0}^7d_r L_{j+r}(x),\qquad
 V_j(T)=\frac1{1944}\int_{(0,T]}e^{-3t/2}P_j(3t)
                   e^{-t/2}(d\Psi_K+g_K(t)\,dt).
 \tag{1}
$$
The apparent singularity at zero is removable in the integrand since $P_j(0)=0$. All sums over primes are finite at finite $T$. The remaining integral uses only the signature.

Define
$$
 {\cal B}_n=2^{-n}\sum_{j=0}^n\binom nj V_j(4n)^2.
 \tag{2}
$$
I prove
$$
 \boxed{\quad \mathrm{RH}(\zeta_K)\quad\Longleftrightarrow\quad
   \text{for every }n_0\text{ there exists }n\ge n_0\text{ with }{\cal B}_n\le1+n.\quad}
 \tag{3}
$$
One may replace $1+n$ by any function tending to infinity with subexponential growth. In the positive case the numbers converge to a finite limit. Otherwise they grow exponentially at **every** sufficiently large stage.

## 2. Where the eight integers come from

For a nontrivial zero $\rho$ put
$$
 u_\rho=\frac{\rho+1}{\rho-2},\qquad
 \lambda_\rho=\frac1{(2-\rho)(1+\rho)},\qquad
 W(X)=X(1-9X/4)(1-2X)^2.
$$
The fractional linear coordinate belongs to the family used in [Sekatskii's generalized Li criterion](https://arxiv.org/abs/1304.7895), following [Bombieri and Lagarias](https://websites.umich.edu/lagarias/doc/bombieri.pdf). Here I use an absolutely summable weight and a binomial average of squares. The identity
$$
 u_\rho+u_\rho^{-1}=2-9\lambda_\rho
$$
follows by multiplying out. Write $D(Z)=\sum_{r=0}^7d_r Z^r$ and $C(Z)=(Z-1)D(Z)$. Then
$$
 D(Z)=(1-Z)(Z+1)^2(2Z+1)^2(Z+2)^2,\qquad
 C(u_\rho)=2916\,u_\rho^4 W(\lambda_\rho).
 \tag{4}
$$
The zero at 1 of $C$ has order two. The two poles at $s=0,1$ map to $-1/2,-2$, both double roots. The point $s=1/2$ maps to $-1$. These account for the four double factors in (4).

There is an equivalent construction directly on the original [moments](PrimeComparison.md). Write $a_l$ for the full four-term difference at index $l$. Thus $a_l=\tfrac12\sum_\rho W(\lambda_\rho)\lambda_\rho^l$ with multiplicity. Define
$$
 Q_0=1,\quad Q_1=1-9X/2,\quad
 Q_{j+2}=(2-9X)Q_{j+1}-Q_j.
$$
At a zero this is $Q_j(\lambda_\rho)=(u_\rho^j+u_\rho^{-j})/2$. Reflection $\rho\mapsto1-\rho$ interchanges the two powers. Consequently the linear reading $\ell(X^l)=a_l$ satisfies
$$
 \ell(Q_{j+4})=\frac12\sum_\rho W(\lambda_\rho)u_\rho^{j+4}
   =\frac1{5832}\sum_\rho C(u_\rho)u_\rho^j.
 \tag{5}
$$
At a critical-line zero, $|u|=1$ and this recurrence is the real part of a rotation by a unit quaternion in any fixed complex slice. Indeed for an imaginary unit $I$ and $u=\cos\theta+I\sin\theta$ the real part of $u^j$ follows the recurrence with coefficient $2\cos\theta$. The Frobenius paint determines the prime weights. This separate rotation accounts for the moment index.

## 3. Checking the prime identity

Write $C(Z)=\sum_{r=0}^8 c_r Z^r$ and let $H_K$ be the logarithmic derivative of the completed Dedekind zeta with the poles removed by $s(s-1)$. For $l\ge2$ the differentiated order-one product gives
$$
 \sum_\rho(2-\rho)^{-l}
   =(-1)^{l-1}H_K^{(l-1)}(2)/(l-1)!.
$$
Expand $u^{j+r}=(1-3/(2-\rho))^{j+r}$ **before** summing over zeros. The constant and first powers cancel by $C(1)=C'(1)=0$. Thus (5) is
$$
 -\frac1{5832}\sum_{l=2}^{j+8}
    \frac{3^l H_K^{(l-1)}(2)}{(l-1)!}
    \sum_{r=0}^8 c_r\binom{j+r}{l}.
 \tag{6}
$$
The prime, gamma and pole terms of the logarithmic derivative give, for $h\ge1$,
$$
 H_K^{(h)}(2)=-\int_0^\infty (-t)^h e^{-2t}(d\Psi_K+g_K(t)\,dt).
$$
In particular the factors $1/2$ from the real gamma derivative give the series $\sum_{k\ge0}e^{-2kt}$ after rescaling. The logarithm of the discriminant and constant powers of $\pi$ disappear on differentiation. The two pole derivatives give $-1-e^t$ inside $g_K$. Absolute convergence follows term by term at $s=2$.

Put $L_{-1}^{(1)}=0$ and $L_{m-1}^{(1)}(x)=\sum_{l=1}^{m}\binom ml(-x)^{l-1}/(l-1)!$. Since $L_m^{(1)}-L_{m-1}^{(1)}=L_m$, the filter in (6) is
$$
 \sum_{r=0}^8 c_r L_{j+r-1}^{(1)}(x)=
 \sum_{r=0}^7d_r L_{j+r}(x)=P_j(x).
$$
The term $l=1$ adds zero. The factor $3/5832=1/1944$ proves $V_j(\infty)=\ell(Q_{j+4})$. The endpoint $4n$ in (2) cuts the actual integral (1). In general cutting the integral and cutting the original moments before applying $Q_{j+4}$ give different finite values.

### The exact difference at a finite cutoff

For a single prime ordinate $t$ let $E_t(X^l)$ be coefficient $l$ of
$$
 \frac{\exp(t(3-\sqrt{9-4z})/2)}{\sqrt{9-4z}} .
$$
The substitution $z=v(3-v)$ takes the branch at zero to $v=0$. Put $X=1/z$ and $U=1-3/v$ inside the residue. Since $dz=(3-2v)dv$ and $U+1/U=2-9X$,
$$
\begin{aligned}
 E_t\big((1-9X/4)(1-2X)^2Q_{j+4}(X)\big)
   &=\operatorname{Res}_{v=0}e^{tv} W(X)Q_{j+4}(X)\,dv\\
   &=\frac1{5832}\operatorname{Res}_{v=0}
       e^{tv}\big(C(U)U^j+C(1/U)U^{-j}\big)\,dv\\
   &=-P_j(3t)/1944.
\end{aligned}
$$
The first equality uses the coefficient formula with $dz/z$. The second summand inside the second residue is regular. For the first one, direct expansion gives
$\operatorname{Res}_{v=0}e^{tv}(1-3/v)^m\,dv=-3L_{m-1}^{(1)}(3t)$, also for $m=0$ with the convention above.

Thus the finite prime terms agree individually, including the sign from subtracting the prime sum. If $\ell_T$ denotes the original moments with only the prime part cut at $T$, the full identity gives the correction exactly,
$$
 \ell_T(Q_{j+4})=V_j(T)+\frac1{1944}
       \int_T^\infty e^{-2t}P_j(3t)g_K(t)\,dt.
$$
The [finite comparison](s3-height/dyadic_gap.py) checks this sign at 25 dyadic cutoffs in $W$.

## 4. The cutoff error is uniform in every row used

For $|z|<1$ the generating function of the ordinary Laguerre polynomials is $(1-z)^{-1}\exp(-xz/(1-z))$, by summing their finite expansions. On $|z|=1/8$ the largest real part of $-z/(1-z)$ is $1/9$. Hence
$$
 |L_m(3t)|\le (8/7)\,8^m e^{t/3},\qquad t\ge0.
$$
The arithmetic mass at $\log k$ is at most $[K:\mathbb Q]\log k$ by the degree formula. Also $g_K(t)=O_K(e^t)$ for $t\ge1$. Consequently for $T\ge1$
$$
 \max_{0\le j\le n}|V_j(T)-V_j(\infty)|
 \ll_K 8^n(1+T)e^{-2T/3}.
$$
Indeed the prime tail is bounded using $\sum_{k>e^T}(\log k)k^{-5/3}$ and the continuous term by the integral of $e^{-2t/3}$. At $T=4n$ the error tends to zero exponentially since $\log8<8/3$. Every estimate here is unconditional.

Alternatively one may compute $\ell(Q_{j+4})$ from the coefficients of the original prime comparison truncated at $4n$. Its [generating function](s3-height/README.md) on the unit circle gives an error $O_K((1+T)e^{-3T/5})$ for **each** moment, uniformly in its index. The coefficient absolute sum of $Q_j$ is at most $12^j$ by the recurrence. With binomial weights, the square of the error norm is at most a constant depending on the field times
$$
 (1+4n)^2 e^{-24n/5}\left(\frac{1+144}{2}\right)^n,
$$
which tends to zero. The binomial norm suffices for this second cutoff.

## 5. Why the leading term cannot cancel

Group equal zeros. Let $m_\rho$ denote multiplicity, $A_\rho=m_\rho C(u_\rho)/5832$ and
$$
 R=\sup_\rho |u_\rho|,\qquad B=(1+R^2)/2.
$$
The set here is the set of distinct zeros. The identity
$$
 |u_\rho|^2=1+\frac{6(\Re\rho-1/2)}{|\rho-2|^2}
$$
shows that $R\le2$ and by reflection $R\ge1$. If a zero is off the line then $R>1$ and the maximum occurs at a finite ordinate since $|u_\rho|\to1$. Conversely $R=1$ forces the critical line. We have $\sum|A_\rho|<\infty$ by the double zero of $C$ at 1 and the order-one product.

Write ${\cal B}_n^\infty$ for (2) with the integrals extended to infinity. Each reading is real by conjugation. Expanding its absolute square and then applying the binomial theorem gives
$$
 \frac{{\cal B}_n^\infty}{B^n}
 =\sum_{\rho,\sigma} A_\rho\overline{A_\sigma}
    \left(\frac{1+u_\rho\overline{u_\sigma}}{1+R^2}\right)^n .
$$
The modulus of the fraction is at most one. Equality requires both moduli to be $R$ and the two phases to agree, hence $u_\rho=u_\sigma$. The fractional linear map is injective. Thus exactly the maximal diagonal remains in the limit. In the ordinary square without the complex conjugation, it is the corresponding conjugate pairs that remain. Absolute summability gives dominated convergence even when all zeros lie on the line.

Finally $\sqrt{{\cal B}_n}$ is the Euclidean norm of the entries $V_j(4n)$ multiplied by the square roots of their binomial probabilities. The triangle inequality bounds its change by the cutoff error in Section 4. Since $B\ge1$, division by $B^{n/2}$ does not increase that error. Therefore
$$
 \boxed{\displaystyle
 \lim_{n\to\infty}\frac{{\cal B}_n}{B^n}
 = \sum_{|u_\rho|=R}|A_\rho|^2.}
 \tag{7}
$$
The limit is strictly positive. A maximal off-line root cannot map to any of the four zeros of $C$, and in the on-line case there are noncentral zeros. This proves (3). It also gives
$$
 \lim_{n\to\infty}\frac{\log(1+{\cal B}_n)}{n}
  =\log\left(1+3\sup_{\rho}\frac{\Re\rho-1/2}{|\rho-2|^2}\right).
$$
Unlike the horizontal supremum of the real parts alone, this rate discounts large ordinates. Its vanishing is the same critical-line condition.

## 6. The cutoff can grow arbitrarily slowly

Fix any positive $T_n\to\infty$. For $n\ge1$ choose $p_n=\min(1/2,T_n/(64n))$ and form
$$
 Y_n=\sum_{j=0}^n\binom nj p_n^j(1-p_n)^{n-j}V_j(T_n)^2.
$$
Then
$$
 \lim_{n\to\infty}\frac{Y_n}{(1+p_n(R^2-1))^n}
   =\sum_{|u_\rho|=R}|A_\rho|^2 .
 \tag{8}
$$
Indeed, the mean squared cutoff error from Section 4 is
$$
 \ll_K(1+T_n)^2 e^{-4T_n/3}(1+63p_n)^n
 \le (1+T_n)^2 e^{-(4/3-63/64)T_n}.
$$
This tends to zero. The normalized factor for the pair $a=u_\rho\overline{u_\sigma}$ in the full square is the $n$th power of $(1-p+pa)/(1-p+pR^2)$ with $p=p_n$. Its modulus is at most one. The difference between the squares of the denominator and the modulus of the numerator is
$$
 2p(1-p)(R^2-\Re a)+p^2(R^4-|a|^2).
$$
Unless $a=R^2$ this is at least $p(R^2-\Re a)>0$. The denominator stays bounded and $np_n\to\infty$, so the power tends to zero. The same summable majorant as before proves (8).

For example choose $T_n=\log(n+1)$. Only ideal powers of norm at most $n+1$ enter the $n$th reading. Off the line the growth is asymptotic to a positive constant times $(n+1)^{(R^2-1)/64}$, since $np_n^2\to0$. On the line the readings converge. Thus $Y_n\le1+\log(n+1)$ arbitrarily late is another equivalent arithmetic target. The price of delaying the cutoff is that the effective order of the Laguerre readings is $np_n$. The number of orders carrying appreciable weight must still grow.

## 7. What this asks of the cylinder

For $W$, Liu's split example, [Theorem 12.2](https://arxiv.org/pdf/2612.28560#page=42) and the available Artin holomorphy identify the same field condition with $C(T)=o(T)$. Equations (1)–(3) give one explicit prime estimate to try. At each integer $n$ paint the centered prime-power measure by the eight signed profiles for $0\le j\le n$. Sum their squared readings with binomial probabilities. It suffices to stay below $1+n$ at arbitrarily large stages, with no search over polynomial coefficients or interval configurations.

The unproved input is this upper bound for the actual arithmetic measure. Passing from a hypothetical off-line zero to a growing positive contribution proves the necessity of that input. It does not bound the prime sum. The exact rate in (7) also shows why a uniform upper bound for the mean square would be consequential.
