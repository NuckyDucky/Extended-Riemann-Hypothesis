# Which prime powers can the cylinder discard?

I use the spline, H, pole subtraction and Cauchy norm of [Energy](Energy.md), with fixed $0<a<1$. Group equal addresses as in [Nested](Nested.md). For one fixed unitary cusp form over a number field write $q=q_v$ for a prime ideal norm, $a_r(v)=\sum_i\alpha_{v,i}^r$. Here $a_r$ is the trace at exponent r and $n$ is the rank. The term at $r\log q$ contributes $a_r(v)(\log q)q^{-r/2-irt}w_N(r\log q)$ to the transform. The prime transform P keeps the $r=1$ terms of the full corrected transform D and **keeps its continuous pole subtraction**. A sign change applies to the whole reading. I take $b$ to be the supremum of the absolute horizontal zero displacements from $1/2$.

## Fixed-member result

For ranks 1 through 4, put

$$
 c_\lambda=\mathop{\mathrm{poleord}}\nolimits_{1+2i\lambda}L(s,\pi\times\pi)
         -2\mathop{\mathrm{poleord}}\nolimits_{1+2i\lambda}L(s,\wedge^2\pi).
$$

Use positive pole orders, zero at regular points, and the trivial product 1 for the exterior square in rank one. I define the exterior L-function by the product of the transferred standard factors. Agreement of local factors away from finitely many places suffices. Only finitely many terms occur. Then

$$
 P_N(t)=D_N(t)-\tfrac12\sum_\lambda c_\lambda H(i(\lambda-t))^N+R_N(t),
\quad N^{1/4}\|R_N\|_C\to0,\qquad
 \sup_{|t|\le C\log N}|R_N(t)|\ll_{A,C}N^{-A}
$$

for any fixed positive A and C. No RH assumption enters this approximation. For a finite product add the corrections and multiplicities before squaring.

* The prime energy has the full growth rate $\lim N^{-1}\log(1+\|P_N\|_C)=\log H(b)$. Thus any fixed positive energy threshold met at arbitrarily large N tests RH. This does not establish the threshold.
* On RH the signed coefficients of the translated profiles are $d_\gamma=-m_\gamma-c_\gamma/2$, including previously absent frequencies. In particular

$$
 \lim\sqrt N\|P_N\|_C^2=\frac{\sqrt{3/\pi}}a
 \sum_\gamma\frac{|d_\gamma|^2}{1+\gamma^2}.
$$

This follows from the separated fixed peaks and tail estimate of Energy. I give the stronger estimate on polynomial frequency ranges below. All constants here can depend on the member.

## Why it works

Write $A_v=\max_i|\alpha_{v,i}|$. The two estimates needed here are

$$
 A_v\le q^{1/2-\delta},\qquad
 \sum_{q\le X} A_v^2\log q\ll X. \tag{1}
$$

The first follows from [Thorner §3.1](https://arxiv.org/pdf/2404.06482#page=5). For every fixed unitary cusp form $\sigma$, the sum of $|a_1(v,\sigma)|^2\log q$ over unramified $q\le X$ is $O_\sigma(X)$. Indeed majorize each dyadic interval using a nonnegative smooth bump on $[1/4,2]$, at least one on $[1/2,1]$, against the nonnegative coefficients of the negative logarithmic derivative for $\sigma\times\tilde\sigma$ [Harcos and Thorner, Lemma 3.1](https://arxiv.org/pdf/2303.16889#page=8). Mellin inversion with bump transform G gives a pole term $O(X)$, zero terms bounded by $X\sum_\rho |G(\rho)|$, and $O(X^{1-\eta})$ for the gamma integral shifted to $1-\eta$ above all gamma poles in real part. The reflected Euler terms vanish by support for large X. The contour and local zero count are as in Energy, using a far right line and the shifts $>-1$ from [Thorner §3.2, (3.4)–(3.7)](https://arxiv.org/pdf/2404.06482#page=6). G decays faster than any power in a fixed strip. Summing the dyadic bounds proves the estimate.

Outside finitely many places the elementary symmetric coefficients obey $|e_{n-k}|=|e_k|$ by unitarity, $|e_n|=1$, and the polynomial root bound gives $A_v\le2\max_k |e_k|^{1/k}$ for $1\le k\le n$, by a geometric sum. Through rank five this yields $A_v^2\ll1+|a_1|^2+|e_2|$. In ranks 2 and 3 the exterior square is the central character or the contragredient twisted by that character. In rank 4 use the unitary cuspidal summands in [Kim, Theorem 5.3.1](https://www.academia.edu/48261426/Functoriality_for_the_exterior_square_of_operatorname_GL_4_and_the_symmetric_fourth_of_operatorname_GL_2_). The preceding trace estimate and Cauchy–Schwarz give (1), since $\sum_{q\le X}\log q\ll_K X$ by the rational Chebyshev bound. The argument covers rank five if such a unitary exterior-square transfer is supplied, and higher ranks given that transfer and (1).

The terms $r\ge3$ have exponentially small total variation after windowing. Indeed their absolute unwindowed weights are bounded by
$n A_v^2(\log q)q^{-1}q^{-\delta(r-2)}$.
Extract $q^{-\delta r/6}\le e^{-\delta(1-a)N/6}$ and sum the remainder geometrically and dyadically by (1).

For an auxiliary L-function F write

$$
 B_F(t)=\sum_{v,r\ge1}a_r(v,F)(\log q)\,q^{-r-2irt}\,w_N(2r\log q).
$$

The removed squares equal $B_{\pi\times\pi}-2 B_{\wedge^2\pi}$ up to exponentially small total variation. At good places the coefficient difference is $a_r^2-2e_2(\alpha^r)=a_{2r}$. The extra $r\ge2$ terms are therefore already covered by the higher-power estimate. At the finitely many exceptional places each auxiliary parameter has modulus at most $q^{1-\epsilon}$ by the same local bounds, so its tail is exponentially small.

Apply the contour of Energy with transform $\frac12H((s-1)/2-it)^N$, by $y=2r\log q$. Each pole at $1+2i\lambda$ gives $+\frac12 H(i(\lambda-t))^N$. Left poles and gamma integrals cost $O(e^{-cN}\log(3+|t|))$ by moving the direct gamma line to $1-\eta$ and leaving the reflected one far to the right in its dual variable. Indeed the reflected transform has argument $-s/2-it$, and the direct line clears all gamma poles for sufficiently small $\eta>0$. Each zero gives $-\frac12 H((\rho-1)/2-it)^N$. All auxiliary zeros have real part strictly below one by [Brumley, Corollary 6](https://arxiv.org/pdf/math/0306052#page=14), undoing any fixed vertical twists. For $|t|\le C\log N$, zeros within 2 of $2t$ in ordinate have gap from the edge $\gg(1+\log N)^{-B}$ for fixed B by that result. Their profiles decay faster than any inverse power. For the rest use a uniform geometric bound leaving two powers for summation.

For the scaled norm, each fixed zero tends to zero exponentially. The tail proof in Energy applies uniformly to real shifts $x=(\Re\rho-1)/2\in[-1/2,0]$ at ordinates $\Im\rho/2$. Indeed $|H(x+iu)|/H(x)$ is the characteristic modulus of the exponentially tilted uniform density, with variance uniformly bounded below by compactness. Hence the same uniform Gaussian bound near zero, strict gap on compact annuli and $O((1+|u|)^{-1})$ decay apply. Unit counts still hold after halving ordinates. This proves both residual estimates.

## Polynomial scans and an arbitrarily high power saving in norm

For each of the ranks and transfers proved above and every fixed $A,C>0$, one can take

$$
 \sup_{|t|\le C N^A}|R_N(t)|\ll e^{-c\sqrt N},\qquad
 \|R_N\|_C\ll_L N^{-L}\quad\text{for every fixed } L>0.
$$

Constants here may be ineffective. The subscript on the norm denotes the Cauchy measure as in Energy.

Apply [Harcos and Thorner, Theorem 1.1 and (1.8)](https://arxiv.org/pdf/2303.16889#page=3) separately to the fixed pair $\pi,\pi$ and to each fixed exterior-square constituent paired with the trivial character. For any $\epsilon>0$ the zero-free width at height u is at least a constant times $(1+|u|)^{-\epsilon}$. The paper states this consequence directly after (1.8). To obtain it from the twist conductor bound one uses exponent $\epsilon/[K:\mathbb Q]$ on the conductor. Constants depend on the pair and exponent. The older [Brumley, Corollary 6](https://arxiv.org/pdf/math/0306052#page=14) already suffices for the logarithmic scan with its one fixed polynomial exponent.

Take $\epsilon=1/(2A)$. For a zero with $|\Im\rho-2t|\le2$ the gap is at least $cN^{-1/2}$, so the Nth power of the profile has modulus at most $\exp(-(1-a)c\sqrt N/2)$ by positivity and support of the step distribution. Unit counts cost $O(\log(3+|t|))$. For all other zeros the imaginary part of the profile argument has modulus at least 1. Compactness and inverse-power decay give a uniform ratio below one, reserving two powers for the summable tail. The gamma and exceptional-place terms in the preceding contour calculation decay exponentially there. This proves the first bound after shrinking c.

At every real t the same estimate with the two reserved powers but no gap gives $|R_N(t)|\ll\log(3+|t|)$, since every auxiliary zero profile has modulus at most one. Integrating outside $N^A$ costs $O(N^{-A}\log^2 N)$ in squared Cauchy norm. Taking $A>2L$ gives the second bound. Neither conclusion involves a zero hypothesis on the original channel.

The constants depend on the fixed representations. I keep the full powers in [JointFamily](JointFamily.md) because these individual bounds alone cannot justify dropping powers uniformly over a growing list.

## Weaker inputs and examples

* For growth and decay alone, (1) suffices in any rank. The absolute square measure before windowing has bounded mass per unit log interval by (1). After windowing its total mass is bounded and its maximal unit mass is $O(N^{-1/2})$ by the spline estimates of [Tower](Tower.md). Summing the exponential kernel over intervals gives squared norm $O(N^{-1/2})$. This includes all tempered examples. Mere subexponential norm of the discarded part transfers the growth rate, without guaranteeing decay.
* For sharp energy, given negligible higher powers, even a qualitative square asymptotic suffices. Suppose

$$
 E(X)=\sum_{q\le X}a_2(v)\log q-\sum_\lambda c_\lambda\int_1^X u^{2i\lambda}du=o(X)
$$

with finite spectrum. Put $g(y)=e^{-y/2}E(e^{y/2})$. The residual square measure is $w_N(dg+g\,dy/2)$. Its exponentially damped prefix is $w_Ng-K*((w_N'+w_N/2)g)$ for $K(y)=e^{-y}1_{y\ge0}$, by parts. Young's inequality gives $o(N^{-1/4})$ in norm since g tends uniformly to zero on the support and $\|w_N\|_2+\|w_N'\|_2\ll N^{-1/4}$ by the translated-density derivative formula. For pointwise error, integration by parts gives $O((1+|t|)\sup_{\mathrm{supp}\,w_N}|g|)$. Saving every log power in E suffices even on polynomial scans. A single fixed exponent in a polynomial zero-free region suffices for only a limited range of scan powers by this method.
* At zero, a quadratic character has $c_0=1$, a nonquadratic finite-order character has $c_0=0$, and zeta has $c_0=1$ with both original poles subtracted. Replacing $L(s)$ by $L(s-i\tau)$ translates the correction to $\tau$. For the cubic $X^3-X-1$ the standard permutation trace minus the trivial character has values $2,0,-1$ at the identity, transpositions and three-cycles. On squaring group elements these become $2,2,-1$, with class-weighted average one. The polynomial is irreducible by the rational root test and the discriminant $-23$ is nonsquare, so the splitting group is $S_3$. [Chebotarev for a fixed field](https://arxiv.org/pdf/1803.02823#page=3) and partial summation give the square mean one, omitting 23. The [signed prime check](../checks/delta/Transport.py) takes the opposite overall sign and gives $m_0+1/2$. For [symmetric powers of Δ](Tower.md) the mean is $(-1)^j$, so the paired first and third give $1-m_0=0$. A cancelled central peak cannot fund a lower bound.
* Prime ideals can sit at rational prime powers. To keep only rational primes instead, group by $p^k=q_v^r$ first. At $k=2$ the coefficient divided by $\log p$ is $\sum_{f_v=1}a_2(v)+2\sum_{f_v=2}a_1(v)$ over $v\mid p$. Recheck the square mean and higher-power bound in that convention. Temperedness suffices for growth there. The free complex interpolation price does not supply the distinct signed prime selections required by a scan restricted to distinct signed primes, nor uniform constants for an increasing family.
