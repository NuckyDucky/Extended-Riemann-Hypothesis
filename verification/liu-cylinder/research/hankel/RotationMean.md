# How small can the integer rotation reading be?

*Nick Scott · 20 December 2026 · Written argument*

For the splitting field $W$ of $x^3-x-1$, use the [integer reading](IntegerRotation.md#1-a-reading-on-the-original-cells) $\mathcal S(T)$ with
$$
 T=4R^2,\qquad d=\lfloor R^4\rfloor,\qquad Y=e^T.
$$
Its inputs are ordinary integers and the first powers of completely split primes. I get the unconditional lower bound
$$
 \liminf_{R\to\infty}\frac{R^3\mathcal S(4R^2)}{\log R}\ \ge\ \frac58.       \tag{1}
$$
If every nontrivial zero of $\zeta_W$ is on the line, then
$$
 \mathcal S(4R^2)\ \asymp_W\ \frac{\log R}{R^3}.                       \tag{2}
$$
With even one zero off the line the ratio in (1) tends to infinity, by the [rotation growth argument](Rotation.md#4-why-cancellation-cannot-hide-the-leading-rate). Thus an upper bound of the order in (2) along an unbounded sequence is also sufficient for the line. I do not prove that upper bound independently. The number $5/8$ counts forced coincidences. I make no claim that it is an asymptotic constant.

## 1. Keeping the angle in the error estimate

Write $U$ for the vector from the signed integers in §2 of [IntegerRotation](IntegerRotation.md), in the even coordinates before changing to the rotation basis. Its squared norm is $\mathcal S(T)$. Write $U_\infty$ for (9) of [Rotation](Rotation.md). I first show, with no hypothesis on zeros,
$$
 \|U-U_\infty\|\ll\frac{\log R}{R^2}.                                \tag{3}
$$
This matters because the older error of order $1/R$ is bigger than the length predicted by (2).

For $0\le\sigma\le1$ and $R\ge2$, put
$$
 d\mu_R(y)=\frac{R\,dy}{R^2+y^2}=d\theta,\qquad \theta=\arctan(y/R).
$$
Keep the amplitude inside the double integral in the proof of (4)–(5) of [IntegerRotation](IntegerRotation.md#3-a-bound-for-many-powers-at-once). The estimate before replacing the amplitude by its supremum is
$$
 \|J_\sigma(A)\|^2\ll
 \frac{e^{4\sigma^2R^2}}{R^2}\iint
 |A(y)A(y')|\,e^{-d\sin^2(\theta-\theta')/4}\,d\theta\,d\theta'.
$$
Use $2|ab|\le |a|^2+|b|^2$ and integrate the other angle over a period. This contributes $O(d^{-1/2})$. Hence
$$
 \|J_\sigma(A)\|\ll e^{2\sigma^2R^2}R^{-2}\|A\|_{L^2(\mu_R)} .           \tag{4}
$$
The measure has mass $\pi$, so square integrability also gives absolute convergence of the original vector integral for fixed $R$.

### The square contribution

Use $\sigma=1/R$. Any selection of prime squares gives an amplitude
$$
 A(y)=\sum_p a_p e^{-2iy\log p},\qquad |a_p|\le6(\log p)p^{-1-2/R}.
$$
The series is absolutely convergent by Chebyshev. The Fourier integral of $d\mu_R$ at frequency $v$ is $\pi e^{-R|v|}$, by the residues at $\pm iR$. Set $m_j=\sum_{j\le R\log p<j+1}|a_p|$. Then
$$
 \|A\|_{L^2(\mu_R)}^2
 \le\pi\sum_{j,k}m_jm_k e^{-2(|j-k|-1)_+}\ll\sum_jm_j^2.             \tag{5}
$$
The last inequality uses the same two-square inequality and a summable geometric series.

Write each bin as $[a,b)$ with $b=ae^{1/R}$. If $a<R$, at most three integers occur, so these bins cost $O(\sum_{n\ge2}(\log n)^2/n^2)=O(1)$ in (5). If $a\ge R$, let $N=\lceil b\rceil-1$ and $k=N-\lceil a\rceil+1$. For large $R$, $k\le4a/R<a$. Every prime in the bin divides $\binom Nk$ because it occurs in the numerator and exceeds $k$. For nonempty bins,
$$
 \sum_{a\le p<b}\log p\le k\log(eN/k)\ll (a/R)\log R
$$
by monotonicity in $k\le N$. Thus $m_j\ll(\log R)/R$ here. Since $\sum m_j\ll R$ by Chebyshev and partial summation, (5) is $O(\log R)$. The **whole square vector** costs $O(\sqrt{\log R}/R^2)$, uniformly over the selection.

The powers of order at least three and the ramified first power have bounded amplitude on this contour, giving $O(R^{-2})$. For the omitted ideal powers with log norm greater than $T$ use $\sigma=1$. The amplitude is $O(e^{-T/2})$ by the same Chebyshev estimate as in [Rotation, §3](Rotation.md#3-why-the-prime-cutoff-can-be-exactly-t), which pays for $e^{2R^2}$ in (4). Their total cost is $O(R^{-2})$.

### A positive finite calculation

For real coefficients at $p_1<\cdots<p_l$, $l\ge1$, the exact left-hand side of (5) also has a linear-time evaluation. Put $r_j=(p_{j-1}/p_j)^{2R}$ for $2\le j\le l$. Starting at $b_l=a_{p_l}$, set $b_{j-1}=a_{p_{j-1}}+r_j b_j$. Then
$
 \pi^{-1}\|A\|_{L^2(\mu_R)}^2=b_1^2+\sum_{j=2}^l(1-r_j^2)b_j^2 .
$
To check it, telescope the differences $b_{j-1}^2-r_j^2 b_j^2$. Each cross term $2a_{p_i}a_{p_j}$ for $i<j$ occurs with weight $r_{i+1}\cdots r_j=(p_i/p_j)^{2R}$. This counts arithmetic operations with the $r_j$ given. It evaluates the square error alone.

### Replacing the continuous density

For the sum minus integral $A_Y$ in [IntegerRotation, §4](IntegerRotation.md#4-replacing-the-pole-and-gamma-terms-by-the-integers), I use
$$
 \int_H^{2H}|A_Y(y)|^2\,dy\ll H\log(2H)\qquad(H\ge1,\ Y\ge1).           \tag{6}
$$
Stop first at $V=\min(Y,\lceil3H\rceil)$. The integral of $x^{-1/2-iy}$ from $1$ to $V$ is $O(H^{-1/2})$ for $H\le y\le2H$. In the squared sum the diagonal contributes $O(H\log(2H))$. For $m<n\le V$ the off-diagonal cost is at most $2/(\sqrt{mn}\log(n/m))$ per ordered pair. For $m<n/2$ summing in $m$ gives $O(1)$ for each $n$. For $m\ge n/2$ use $O(1/(n-m))$.

When $Y>V$, the remaining error is $O(H^{-1/2})$ pointwise. Indeed, for $s=1/2+iy$ compare $f(m)=m^{-s}$ with $\int_m^{m+1}f$ on full cells. The difference is $-\int_0^1(1-v)f'(m+v)\,dv$. For $M\ge3H$, in any subinterval of $[M,2M)$, the phase $-y\log(m+v)$ has monotone consecutive increments of magnitude comparable to $H/M$ and at most $2/3$, uniformly for $0\le v\le1$. The exponential sum is $O(M/H)$. To see this, write each exponential as its forward difference divided by $e^{i\Delta_m}-1$ and telescope. Both the endpoint reciprocals and their total variation are $O(M/H)$ by monotonicity of $\cot(\Delta_m/2)$. Partial summation against $-s(m+v)^{-3/2}$ now costs $O(M^{-1/2})$. Sum over doubling ranges starting at $V$. The possible initial and final endpoint discrepancies are also $O(V^{-1/2})$. This proves (6) uniformly even at integral $Y$.

On $|y|\le1$, direct comparison on unit cells gives $A_Y(y)=O(1)$. Summing (6) for positive and negative dyadic ranges with weights at most $\min(1/R,R/H^2)$ gives $\|A_Y\|_{L^2(\mu_R)}^2\ll\log R$. The gamma term is $O(\log(2+|y|))$ and its angular norm is $O(\log R)$ by integrability of $\log^2(\sec\theta)$. The remaining two pole terms already cost $O(R^{-2})$ in §4 there. Applying (4) at $\sigma=0$ finishes (3).

## 2. A lower bound from repeated zeros

Assume in this section that all the nontrivial zeros of $\zeta_W$ lie on the line. Put $w_\gamma=(R^2+\gamma^2)^{-1}$ and $\theta_\gamma=\arctan(\gamma/R)$. With both signs of the ordinates and all multiplicities included, (6) and (9) of [Rotation](Rotation.md#2-the-vector-before-truncation) give
$$
 \|U_\infty\|^2=\tfrac14\sum_{\gamma,\gamma'}
 w_\gamma w_{\gamma'}\cos^{2d}(\theta_\gamma-\theta_{\gamma'}).          \tag{7}
$$
Every term is nonnegative. Retain every pair at the same ordinate, including different copies.

Let $K=\mathbb Q[x]/(x^3-x-1)$. The permutation representation of $S_3$ splits as the trivial plus the standard representation. The regular representation contains the trivial and sign representations once each and the standard twice. Artin factorization gives
$$
 \zeta_K=\zeta L_{\rm std},\qquad
 \zeta_W=\zeta L_{\rm sgn}L_{\rm std}^2 .
$$
Here the quadratic factor is entire and the standard factor is entire by induction from a nontrivial character of $A_3$. In particular the nontrivial zeros of $\zeta_K$ and $\zeta$ are on the line under the hypothesis of this section.

At a given ordinate let the three factor multiplicities be $a,b,c$. The contribution in the diagonal of (7) uses
$$
 (a+b+2c)^2\ge a+b+4c=m_W+2m_K-2m_{\mathbb Q},
$$
where $m_F$ is the multiplicity for $\zeta_F$. This includes any central zeros and needs no simplicity assumption.

For each of these fields of degree $n_F$ let $\xi_F$ be the completed Dedekind function with its poles removed by $s(s-1)$, and let $f_F(R)=(\xi_F'/\xi_F)(1/2+R)$. Pairing in the entire product as in (8) of [Rotation](Rotation.md) gives
$$
 f_F(R)=\sum_{\gamma_F}\frac{R}{R^2+\gamma_F^2},\qquad
 \sum_{\gamma_F}\frac1{(R^2+\gamma_F^2)^2}
 =\frac{f_F(R)-R f_F'(R)}{2R^3}
 =\frac{n_F\log R}{4R^3}+O_F(R^{-3}).                                \tag{8}
$$
The sums converge locally normally for $R>0$. For the last equality the real gamma factors give $f_F=(n_F/2)\log R+O_F(1)$ and $f_F'=O_F(1/R)$ by the digamma and trigamma series. The Euler terms and their derivatives are exponentially small. Applying (8) with degrees $6,3,1$ gives
$$
 \|U_\infty\|^2\ge\frac{6+2\cdot3-2\cdot1}{16}
                         \frac{\log R}{R^3}-O_W(R^{-3}).
$$
By (3) the length error is $o(\sqrt{\log R}/R^{3/2})$, so (1) follows in this case. If a zero lies off the line, the lower exponential rate in [Rotation, §4](Rotation.md#4-why-cancellation-cannot-hide-the-leading-rate) and (3) give (1) directly. This removes the assumption for (1).

## 3. Counting close pairs for the reverse estimate

**Assume the line throughout §§3–4.** For $H\ge e^4$, the number of ordered pairs with $|\gamma|,|\gamma'|\le2H$ and $|\gamma-\gamma'|\le\Delta$ satisfies
$$
 N_H(\Delta)\ll_W H\log H\,(1+\Delta\log H)\qquad(\Delta\ge0).          \tag{9}
$$
Here is a derivation for the exact use in (7). It keeps the repetitions in the count.

Take $\lambda=(\log H)/4$, $h(t)=(\sin(\lambda t/2)/(\lambda t/2))^2$, $h(0)=1$, and $P(t)=\sum_\gamma h(t-\gamma)$. Its kernel transform in the convention $\widehat h(v)=\int h(t)e^{-itv}dt$ is $(2\pi/\lambda)(1-|v|/\lambda)_+$, by convolving two intervals. Write $D$ for the log derivative of the discriminant and gamma factors from §4 of [IntegerRotation](IntegerRotation.md). Set $-\zeta_W'/\zeta_W(s)=\sum_n\Lambda_W(n)n^{-s}$ in the half-plane of absolute convergence. Then
$$
\begin{aligned}
 P(t)={}&h(t+i/2)+h(t-i/2)
 +\frac1\pi\int_{\mathbb R}h(t-u)\Re D(1/2+iu)\,du\\
 &-\frac2\lambda\Re\sum_{2\le n\le e^\lambda}
 \frac{\Lambda_W(n)}{n^{1/2+it}}\left(1-\frac{\log n}{\lambda}\right).
\end{aligned}                                                         \tag{10}
$$

For details integrate $(\xi_W'/\xi_W)(s)h(t+i(s-1/2))$ around the strip from $-1/2$ to $3/2$ with the right edge upward, dividing by $2\pi i$. On the left use $s\mapsto1-s$ and the functional equation. The two right-edge factors are then $h(t\pm i(s-1/2))$. To justify the horizontal limits, the real part of the paired log derivative at $3/2+iu$ gives
$$
 \sum_\gamma(1+(u-\gamma)^2)^{-1}\ll_W \log(2+|u|)
$$
by the gamma bound and the absolutely convergent Euler series. Choose heights in $[j,j+1]$ and their negatives a distance $\gg_W1/\log j$ from every ordinate, using this bound on the local count. Comparing the partial fractions at the same height across the strip gives $O_W(\log^2 j)$ for the log derivative. For distances at most one use the separation, and for larger distances the difference of fractions is $O((u-\gamma)^{-2})$. The horizontal integrals therefore tend to zero.

Shift the gamma and rational terms to $1/2$. The pole of $1/(s-1)$ contributes the two displayed evaluations of $h$. On the line the sum $1/s+1/(s-1)$ is purely imaginary and odd in the ordinate, so its integral cancels. The gamma terms combine by reflection. On the right edge insert the absolutely convergent Euler series, then shift the integral of each individual exponential to $1/2$ and apply $\widehat h$. Only finitely many terms survive. This gives (10).

On $|t|\le4H$, the integral term is $O_W(1)$ since $\int h=2\pi/\lambda$ and $h(u)\ll\min(1,(\lambda u)^{-2})$. The two pole terms have total squared integral $O(e^\lambda/\lambda^4)$ using $|h(t\pm i/2)|\ll e^{\lambda/2}/(\lambda^2(1+t^2))$. For $N=\lfloor e^\lambda\rfloor$,
$$
 \int_{-4H}^{4H}\left|\sum_{2\le n\le N}b_n n^{-it}\right|^2dt
 \ll(H+N\log(2N))\sum_n|b_n|^2.
$$
Indeed use $1/|\log(n/m)|\le N/|n-m|$ on the off-diagonal and $2|b_nb_m|\le |b_n|^2+|b_m|^2$. Since $\Lambda_W(p^a)\le6\log p$, Chebyshev and partial summation give $\sum_{n\le N}\Lambda_W(n)^2/n\ll_W\lambda^2$. Thus
$$
 \int_{-4H}^{4H}P(t)^2dt\ll_W H.                                     \tag{11}
$$

Partition $[-2H,2H]$ into bins using the grid of step $1/\lambda$, counting a boundary point only once. For each full grid cell, including one meeting an endpoint, the sum $P$ dominates a fixed positive multiple of the count $n_j$ in that bin everywhere in the cell. Hence $\sum n_j^2\ll_W H\lambda$ by (11). For a pair in (9) the bin indices differ by at most $1+\Delta\lambda$. At each fixed index difference Cauchy–Schwarz bounds the pair count by $\sum n_j^2$, proving (9).

## 4. Summing the angular contributions

Split positive and negative ordinates and put zero in just one of the two parts. On each side take a first block $|\gamma|<R$ with $H=R$, then $H\le|\gamma|<2H$ for $H=R,2R,4R,\ldots$. Work with the **vector** of each block before summing.

Within a block the angular difference in absolute value is at most $\pi/2$. The derivative of $\arctan(u/R)$ is $R/(R^2+u^2)$, so for an absolute $c>0$,
$$
 \cos^{2d}(\theta_\gamma-\theta_{\gamma'})
 \le e^{-c|\gamma-\gamma'|^2/\Delta_H^2},\qquad
 \Delta_H=\frac{R^2+H^2}{R^3}.
$$
Use (9) at $(j+1)\Delta_H$ with weight $e^{-cj^2}$ for $j\ge0$. Since $w_\gamma\ll H^{-2}$, the squared norm of the block in (7) is
$$
 \ll_W H^{-4} H\log H\,(1+\Delta_H\log H)
 \ll_W \frac{\log H}{H^3}+\frac{\log^2 H}{H R^3}.
$$
Take square roots and sum the norms over doubling ranges and both signs. This avoids any separation assumption at the two ends of the angle interval. The result is
$$
 \|U_\infty\|\ll_W\frac{\sqrt{\log R}}{R^{3/2}}+\frac{\log R}{R^2}.
$$
Now (3) and (1) give (2). The unresolved task is to estimate the signed integer readings in [the finite formula](IntegerRotation.md#1-a-reading-on-the-original-cells) from their arithmetic, without using the line in (9).

## Finite checks

[The exact arithmetic script](s3-height/rotation_mean.py) compares the backward scan with the full angular matrix on 729 signed lists. It also checks (7) against the original coordinates on six synthetic multisets, including repeated and central ordinates, and checks the multiplicity inequality on 512 triples. Those finite examples test the formulas. The estimates above are written proofs.
