# The two-prime block, and where it is cancelled

31 December 2026. Written proof for the **original** corrected mass kernel and signed kernel in [Long](../../ellipse30/Long.md). The sign certificate is [Moment.py](Moment.py). A different proof by selection of a prime is in [FixedK](../long/FixedK.md) and [Population](../long/Population.md). The conclusions concern the actual population, with no assumption on the location of zeros inside the critical strip.

Let $L=\log Z$, $z=L^2$, $R=3\pi/\sqrt{23}$, $B=\prod_{p\le z}P_{0p}(1/p)$, $\lambda=\log(RBL)$ and $M=RB^2 Z/L$. Write $C_k$ for the mass minus signed sum restricted to exactly $k$ rational primes above $z$ occurring once, using the original $\mu_i(d)K_i(d/Z)$ and the same outer cutoff $d\ge Z^{1-\delta}$ for any fixed $0<\delta<1$. Thus $B_0-B_1=\sum_{k\ge2,\ k\ {\rm even}}C_k$. Here $B$ without an index denotes a positive finite Euler product. Let $\kappa=\Phi_0'(1)$, and $\pi_\lambda(k)=e^{-\lambda}\lambda^k/k!$.

**Results.** For every fixed integer $k\ge1$,
\[
 C_k\sim (-1)^{k-1}\kappa\,\frac{BZ}{L^2}\frac{\lambda^{k-1}}{(k-1)!},
 \qquad -0.307<\kappa<-0.291.
\]
In particular $C_2>0$ eventually. In fact $C_2\sim -\kappa e^{-\gamma}Z/(2RL^2)$ by the ordinary Mertens product for the mass coefficients (derived below). For fixed $r\ge1$ and every fixed $A$,
\[
 \sum_{j>r} C_{2j}=-\sum_{1\le j\le r} C_{2j}+O_A(Z/L^A).
\]
This is a cancellation theorem for two different populations. The error remains too big for the power target. In the original shell, $C_2/(\sqrt Z\,b^{49})$ tends to infinity uniformly, since $\sqrt Z\ge b^{J+49}$ and $\log Z\le(2J+102)\log b$. Every fixed nonempty even segment is eventually positive and also too large. Estimating it separately by an upper bound at receiver precision cannot succeed.

There is a stronger distribution law in total absolute error:
\[
 \sum_{k\ge0}\left|(-1)^k C_k-\kappa M\pi_\lambda(k)(k/\lambda-1)\right|=O(M/\lambda).
 \tag{1}
\]
Consequently $\sum|C_k|\sim|\kappa|M\sqrt{2/(\pi\lambda)}$. Each of the four parts obtained by choosing parity and sign accounts asymptotically for one quarter of this absolute mass. On even populations the positive side lies predominantly **below** $\lambda$, the negative side **above** it. The mode $k=2$ by itself is only a vanishing fraction of the total variation. Equation (1) does not give pointwise signs at the transition. Neither the normalization nor this sign law should be applied unchanged to a kernel with additional vanishing moments.

## Arithmetic and analytic inputs

Use the prime-power table of the inverse and the two original series $F_i$. The table is checked in the historical ellipse proofs and [Cube31](../cube/Cube31.lean), including $p=23$. The area count gives $F_0(s)=Rs/(s-1)+O(|s|/(\sigma-1/2))$ in the right half-strip by partial summation, in the sense that the remainder is holomorphic and has that bound. The analogous assertion for $F_1$ has zero main term by the signed discrepancy. At 1, $F_1(1)>0$ follows from $S(31)=0$, $H_a(31)>2/\sqrt{31}$ and the sharp estimate (or the theta proof). Both Euler products converge absolutely for $\sigma>1$.

Here are the precise strip facts used in the contour argument. $H=F_0 F_1^2$ has a simple pole at 1 and nonnegative logarithmic derivative coefficients for $-H'/H$ by the four local tables. The elementary disk argument gives a zero-free strip $\sigma\ge1-c_0/\log(3+|t|)$ for $H$ and hence both factors. For clarity, on disks centered at $2+it$, $|t|\ge3$, of radii $1.1<1.25<1.4$, each series and H have polynomial upper bounds and absolute lower bounds at the center from the Euler product. Jensen bounds the number of zeros in the middle disk by $O(\log(3+|t|))$. Divide by the corresponding disk Blaschke factors of radius 1.25, choosing a slightly larger intermediate radius if necessary to avoid boundary zeros. The quotient has the same boundary modulus and has center modulus bounded below. The real-part estimate for its analytic logarithm (Borel–Carathéodory and Cauchy) gives logarithmic derivative $O(\log(3+|t|))$ on the inner disk. Each reflected-pole term costs $O(1)$. Thus the logarithmic derivative is the sum of the simple zero fractions plus this error, with multiplicity. For $H$, at $\sigma>1$ these fractions have nonnegative real parts. Positivity of $3+4\cos v+\cos 2v$ applied to $-H'/H$ implies, for any putative nearby zero $\beta+it$,
\[
 0\le 3/(\sigma-1)-4/(\sigma-\beta)+O(\log(3+|t|)).
\]
Choosing $\sigma-1$ a sufficiently small constant divided by that logarithm proves the assertion at high frequency. The same inequality as $\sigma\downarrow1$ excludes a boundary zero at any fixed $t\ne0$ (a zero at $2t$ helps); compactness handles the remainder. On a narrower strip, the same disk formula gives $F_i'/F_i=O(\log^2(3+|t|))$ away from the pole at 1. Starting at $1+1/\log(3+|t|)$ with the Euler logarithm and integrating horizontally gives $\log F_i=O(\log(3+|t|))$ in that strip for $|t|\ge3$. These statements require no zero-free conjecture.

For the product normalization one may avoid a sharp PNT. The following short proof gives its exact leading constant. The mass prime-power trace is between 0 and 2, so $\sum_{n\le x}\Lambda_0(n)\ll x$ by Chebyshev. Sum $m\log=m*\Lambda_0$ through $x$ using $\sum_{n\le y}m(n)=Ry+O(\sqrt y)$. The resulting total error is $O(\sqrt x\sum_{d\le x}\Lambda_0(d)/\sqrt d)=O(x)$. Hence $\sum_{d\le x}\Lambda_0(d)/d=\log x+O(1)$. Partial summation yields $\sum_{2\le d\le x}\Lambda_0(d)/(d\log d)=\log\log x+C+O(1/\log x)$. Taking its Laplace mean at scale $\log x=1/v$ gives $\log F_0(1+v)=\log(1/v)-\gamma+C+o(1)$, by $\int_0^\infty e^{-u}\log u\,du=-\gamma$. Compare with the residue to get $C=\gamma+\log R$. The additional powers $p^j>x$ for $p\le x$ cost $O(x^{-1/2})$ by splitting at $\sqrt x$ and bounding geometric tails. Thus $B\sim e^{-\gamma}/(R\log z)$ and $\lambda\sim\log L$.

## Compact generating parameter

For $|x|\le 3/2$ introduce the series with coefficients $(-x)^{k_z(d)}\mu_i(d)$. On $\Re s>1$ it is $F_i(s)^x A_i(s,x)$, where, writing $t=p^{-s}$,
\[
 A_i=\prod_{p\le z} P_{ip}(t)^{1+x}
       \prod_{p>z}(1+x a_i(p)t+\xi_p t^2)P_{ip}(t)^x .
\]
The large factors start at degree two after the constant, uniformly in this disk. The logarithm of each $P$ is taken from its power series, legitimate because its reciprocal roots have modulus at most one. For $\sigma\ge1-1/\log z$ and $z$ sufficiently large the product is $O((\log z)^C)$ by $\sum_{p\le z}1/p\ll\log\log z$ and $p^{1-\sigma}\le e$ at small primes. On a disk of radius $1/(2\log z)$ about 1 its derivative costs at most another $O(\log z)$ by Cauchy. At 1,
\[
 A_0(1,x)=B^{1+x}(1+O(1/z))
\]
uniformly. The cutoff $d<Z^{1-\delta}$ may be restored at $O_A(Z^{-A})$ throughout the parameter disk by rapid kernel decay and a polynomial bound on the weighted coefficients.

Use Mellin inversion of the complete kernels $\widehat K_i(s)=\widehat W(s)\Phi_i(s)$. Shift from $1+1/L$ up to height $T=\exp(\sqrt L)$ to $\sigma=1-\eta$, $\eta=c_1/\sqrt L$, with sufficiently small fixed $c_1$. On the original line the tail costs $O(Z T^{-2})$ by the Euler logarithm and rapid transform decay. In the rectangle the strip bounds above permit polynomial growth in height uniformly in $x$, with an additional polynomial in $L$ near 1. Smooth compact support gives arbitrarily many powers of vertical decay and the series derivatives at these real parts have polynomial growth by the area estimate. Thus the horizontal edges and new vertical line cost $O(Z e^{-c_2\sqrt L})$ for some $c_2>0$. For the signed channel there is no cut. For the mass channel take the slit $[1-\eta,1]$ and the branch of $(s-1)^{-x}$ real on the right for real $x$. With $w=s-1$ near zero, the remaining factor is
\[
 \widehat K_0(1+w)[wF_0(1+w)]^x A_0(1+w,x)
 =\kappa w R^x A_0(1,x)+O(|w|^2(\log z)^C).
\]
This uses $\widehat W(1)=1$ and $\Phi_0(1)=0$. The small circle vanishes since $\Re x<2$. The jump integral of $w^{1-x}e^{Lw}$ divided by $2\pi i$ is $L^{x-2}/\Gamma(x-1)$ up to an exponentially small truncation, by the elementary gamma integral on the two lips and reflection (extend at integer x). The absolute error integral is $O(L^{\Re x-3}(\log z)^C)$. We have proved, uniformly on the disk,
\[
 G(x):=\sum_{k\ge0}(-1)^k C_k x^k
 = \frac{\kappa BZ}{L^2}\frac{\exp(\lambda x)}{\Gamma(x-1)}
  +O\left(Z L^{\Re x-3}(\log L)^C+Ze^{-c_2\sqrt L}\right).
 \tag{2}
\]
At $x=0,\pm1$ the mass singularity is removable **before** the shift, so at those three points only the exponential error remains. In particular the sum over positive even indices is $(G(1)+G(-1))/2-G(0)$ and has that error. At the origin $1/\Gamma(x-1)=-x+O(x^2)$; Cauchy on $|x|=1/\lambda$ now gives the fixed-k formula, including its sign.

## Total variation

Cauchy on $|x|=3/2$ bounds the sum of absolute coefficients of the error in (2) by $O(Z L^{-3/2}(\log L)^C)=o(M/\lambda^A)$ for every fixed A. Rewrite its main term as $\kappa M e^{\lambda(x-1)}(x-1)/\Gamma(x)$. Subtract $\kappa M e^{\lambda(x-1)}(x-1)$. The difference has the additional factor $x-1$ times a fixed entire multiplier, whose absolute coefficient sum is bounded. The absolute coefficient sum of $(x-1)^2e^{\lambda(x-1)}$ is at most $2/\lambda$ by the Poisson expectation of $|(K-\lambda)^2-K|/\lambda^2$. This proves (1).

The Poisson central limit theorem and uniform integrability (bounded second moments) give the absolute first moment $\sqrt{2/\pi}$ after scaling. Parity splits either half equally, since the characteristic function of $(K-\lambda)/\sqrt\lambda$ weighted by $(-1)^K$ has modulus $\exp(-\lambda(1+\cos(t/\sqrt\lambda)))\to0$ for each fixed real t. Applying the ordinary continuity theorem to the two probability laws conditioned on parity gives the same normal limit in both. This proves the four equal shares. In particular almost all absolute weight lives at $k=\lambda+O(\sqrt\lambda)$ in the tightness sense.

## Sign certificate and scope

Write $F_0(1+w)=R/w+a+bw+dw^2+\cdots$. Expansion of the exact multiplier gives $\kappa=-3d+3ab/R-a^3/R^2$. [Moment.py](Moment.py) uses $F_0=\zeta L_\varepsilon$, proved coefficientwise by [Mass31](../mass/Mass31.lean). It bounds the Laurent coefficients with fixed-point integers and exact rational intervals, using $N=1150000$ divisible by 23. For each logarithm split off the binary exponent and use 25 terms of twice the atanh series at a rational of magnitude at most $1/3$. The fixed-point error recurrence is bounded by $1+(1/9)(9/8)=9/8$; the final tail is below one unit. For $0\le j\le3$ the remaining character tail in the jth log moment is bounded by $5\log^j(N)/N$ by the 23-period prefix bound. The zeta tail after subtracting its integral is at most $\log^j(N)/N$ by monotonicity past N. All decisions use rational inequalities, the nine-place decimal endpoints in [Moment.json](Moment.json) are for display. See also [the analytic sign proof](../harmonic/MomentSign.md).

The shift only uses a classical shrinking strip, not the requested square-root line. A fixed extra number of kernel zeros merely differentiates the Poisson profile again. The desired bound depends on the remainder after the signed cancellation of the complete profile. This proof does not price that remainder at a fixed power saving.
