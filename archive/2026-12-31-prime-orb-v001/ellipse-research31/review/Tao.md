# Tao filters for Super Zeta moments and the actual −23 prime-power readings

Written analysis, 31 December 2026. Source is [Lin Tao, Theorem 1, pp. 3–4](https://hexagonmath.org/pdf/2612.13378v1), read in the [local PDF](../tao/Tao.pdf), SHA-256 3a9be07c860c612570c01589dab945f416bb44cc66bbcba378099218d8be4a42. The scope of the numerical check is given below.

## What transfers

The paper compares two scalar signals with separately unknown real damped modes. With at most $L$ modes per signal, a difference has at most $4L$ complex exponentials. Theorem 1 gives an exact short-window alias threshold for its admissible amplitude and frequency ranges, a grid of $4L+1$ sufficient samples, and short-window separation of order $sT^{4L}$ for a drift difference $s$. The grid sufficiency on arbitrary horizons uses only the polynomial calculation (7)–(10). Here the amplitudes and modes are arithmetic, can be infinite, and in the Mellin application can even grow in the sampling parameter. The paper's minimum sample count, two-world alias constructions and noise budgets do not automatically transfer.

For a finite list $z_1,\ldots,z_m$ avoiding 1 put
\[
 P(Z)=\prod_{\nu=1}^m(Z-z_\nu)=\sum_{k=0}^m p_kZ^k,\qquad
 \mathcal T_P F=\sum_{k=0}^m p_k F_k/P(1).
\]
If $F_k=r+\sum b_\nu z_\nu^k+E_k$ then
\[
 |\mathcal T_P F-r|
 \le\mathcal C(P)\max_{0\le k\le m}|E_k|,\qquad
 \mathcal C(P)=\prod_{\nu=1}^m\frac{1+|z_\nu|}{|1-z_\nu|}.
 \tag{1}
\]
This is immediate by evaluating the polynomial and using submultiplicativity of the coefficient one-norm. No distinctness is necessary. Identical sampled modes may be merged, and a term $k^jz^k$ needs multiplicity at least $j+1$ by applying $(z\partial_z)^j$ to $P$. For an infinite absolutely summable remainder $\sum_{n>m}b_n z_n^k$, the actual contribution is exactly $\sum_{n>m}b_nP(z_n)/P(1)$, often far smaller than (1). The finite part matches [E31.Tao.certificate](../tao/Tao31.lean#L84). The disk specialization is inappropriate for modes outside the unit circle.

## The actual reciprocal-cosine spectrum

Let $d$ be the positive real solution of $d=\cos d$. Let $\lambda$ run over zeros of $\cos^2\!\sqrt{\lambda}-\lambda$ with multiplicity. Define the Super Zeta moments $\mathcal Z(l;1)=\sum_\lambda\lambda^{-l}$ for integer $l\ge1$, and the normalized readings $F_k=d^{2(k+1)}\mathcal Z(k+1;1)$.

The nonreal representatives $u_j=x_j+iy_j$ in the first quadrant satisfy $(j-\tfrac12)\pi<x_j<j\pi$ for $j\ge1$, as in [cosine-spectrum, (5)](../../orb-reader30/archive/2026-11-16-super-zeta-v001/sources/foundation/cosine-spectrum.md). To check completeness directly, $u=\pm\cos u$ and the signs of its two coordinates force those intervals. For $y>0$ put $a=y/\sinh y$ and $\theta=\arcsin a$. Then $x=j\pi-\theta$ and $j\pi=\theta+\cosh(y)\sqrt{1-a^2}$. The right side increases from $\pi/2$ to infinity, since its derivative is
$a'(1-a\cosh y)/\sqrt{1-a^2}+\sinh y\sqrt{1-a^2}>0$.
Here $a'<0$ and $y\coth y>1$ by $\tanh y<y$. Thus each interval yields one solution and conjugation and negation give the others. No pure imaginary solution is possible. The real pair is $\pm d$ by monotonicity on $[0,1]$. A multiple root would force $\sin u=\pm1$ and $\cos u=u=0$, impossible. Squaring identifies the sign pair only.

Consequently
\[
 F_k=1+\sum_{j\ge1}\left(z_j^{k+1}+\bar z_j^{k+1}\right),\quad
 z_j=(d/u_j)^2,\qquad |z_j|\le R_j=\frac1{4(2j-1)^2}.
\]
The bound uses $\pi>3$ and $d<3/4$, the latter following from $\cos(3/4)\le1-(3/4)^2/2+(3/4)^4/24<3/4$. Choose both members of each of the first $M$ pairs in $P$, with $2M+1$ samples. Since $\sum R_j\le3/8$ by integral comparison,
\[
 \log\mathcal C(P)\le4\sum_{j\ge1}R_j/(1-R_j)\le2.
\]
At a tail point each linear ratio is bounded by $2R_j/(1-R_j)$. Integrating the tail of $R_j$ gives the full certificate for $M\ge1$ and additive sample errors bounded by $\epsilon$:
\[
 |\mathcal T_P F_{\rm measured}-1|
 \le e^2\epsilon+
 \frac1{4(2M-1)}
 \prod_{j=1}^M\left(\frac{2}{4(2j-1)^2-1}\right)^2 .
 \tag{2}
\]
The product has logarithm $-4M\log M+O(M)$. The mode aliases cannot hit 1 because $|z_j|<1$. The normalization by $d$ and the exact finite nodes are required for this numerical filter. The estimate by itself is not a way to find unknown roots without input. Errors in the nodes must also be budgeted, for instance by adding $\sum_{\nu\le2M}|b_\nu||P_{\rm approx}(z_\nu)|/|P_{\rm approx}(1)|$ to the error and estimating the tail with that same approximate polynomial.

## A reference computation with rational nodes

Here $w=2s$ is the coordinate scaling of Super Zeta, unrelated to a quadratic subfield. Write $G(w)=2\pi^{-w}(2^w-1)\zeta(w)$ for the reconstructed difference at $s=w/2$, using [UnitSpectrum](../../../L37/revision-work/lean-ideal73/SuperZeta/UnitSpectrum.lean#L35). Then in the absolutely convergent range,
\[
 Y_k=\frac12(\pi/2)^{2k+2}G(2k+2)
     =\sum_{n\ge0}(2n+1)^{-2k-2}.
\]
Take $P$ at the $M$ rational nodes $z_j=(2j+1)^{-2}$, $1\le j\le M$. Thus $Y_k=1+\sum_{j\ge1}z_j^{k+1}$. The exact normalized coefficient cost is
$\prod_{j\le M}(1+1/(2j(j+1)))<e^{1/2}$ by alternation. For $n>M$ the sign of $P(z_n)$ is $(-1)^M$, and the normalized magnitude is bounded by $\prod_{j\le M}z_j/(1-z_j)=1/(4^M M!(M+1)!)$. The sum of the remaining $z_n$ is at most $1/(4M)$ by comparison with the integral of $1/(4x^2)$. Hence
\[
 0<(-1)^M(\mathcal T_PY-1)\le \frac1{4M\,4^M M!(M+1)!}.
 \tag{3}
\]

[TaoCheck.py](TaoCheck.py) verifies the sign and bound by rational interval arithmetic for every $1\le M\le32$. It gets the moments independently from $\tan x=\sum T_k x^{2k+1}$, $T_0=1$, $(2k+1)T_k=\sum_{j<k}T_jT_{k-1-j}$ by the differential equation. The identity $Y_k=T_k(\pi/2)^{2k+2}/2$ follows from the partial fraction expansion of tangent. For a direct proof integrate $\tan z/z^{2k+2}$ on the square $|\Re z|,|\Im z|\le N\pi$. The tangent is bounded on its boundary, the integral tends to zero, and the residues at its poles are $-z^{-2k-2}$. The origin gives $T_k$. Rational endpoints for $\pi$ use the alternating series in $16\arctan(1/5)-4\arctan(1/239)$, verified by the tangent addition formula and the first-quadrant angle. [Outputs](TaoCheck.json) are rounded for display only. For 33 samples the coefficient cost was about 1.573374 and the error was about $4.70626\cdot10^{-95}$, below the bound $1.85359\cdot10^{-94}$. This tests the reference reconstruction with known nodes. It does not certify a zero location.

## The actual −23 Mellin experiment

Use $a_0=m$, $a_1=a$ and the unshifted series $F_i(s)=\sum_{n\ge1}a_i(n)n^{-s}$ with the multiplicative table from [Review §2](../../digest31-review/Review.md). Define
\[
 C=2\pi/\sqrt{23},\quad
 D_i(s)=C^{-s}\Gamma(s)F_i(s),\quad
 \Theta_i(v)=\sum_{n\ge1}a_i(n)e^{-Cnv},\quad r_0=3/2,\quad r_1=0 .
\]
The two Gram matrices of $2Q_i/\sqrt{23}$ have determinant 1. Their inverses are quarter-turn conjugates of themselves. Periodization of the Gaussian followed by Fourier expansion thus gives
$\Theta_i(v)+r_i=v^{-1}(\Theta_i(1/v)+r_i)$, with $r_i$ from the origin. In detail, the transform of $e^{-\pi v x^tGx}$ is $v^{-1} e^{-\pi \xi^tG^{-1}\xi/v}$ by the Gaussian integral and diagonalization. The resulting Fourier series converges absolutely. Splitting at 1 now gives
\[
 D_i(s)=r_i\left(\frac1{s-1}-\frac1s\right)
       +\int_1^\infty\Theta_i(v)(v^s+v^{1-s})\,\frac{dv}v.
 \tag{4}
\]
Both completed functions are invariant under $s\mapsto1-s$. The only poles are those of $D_0$ at 0 and 1.

### A small unconditional exclusion window

For $0\le\sigma\le1$, $|\tau|\le1$, $s=\sigma+i\tau$, $D_1$ has positive real part and $D_0$ has no zero. To see this take $q=e^{-Cv}\le 11/40$ for $v\ge1$, using $1.30<C<1.32$. Since $m(n)\le n$ by the table and $a(1)=1$, $a(2)=a(3)=-1$, we have
\[
 \frac12 q<\Theta_1(v)\le 2q,\quad
 \frac{\Theta_1(v)}q\ge1-q-q^2-\sum_{n\ge4}nq^{n-1}>\tfrac12
\]
by evaluating the final geometric bound at $11/40$. For $1\le v\le2$, $\cos(\tau\log v)\ge1/2$, and it stays nonnegative through $v=4$. Since $2\le v^\sigma+v^{1-\sigma}\le2v$, the real part in (4) for row 1 is at least
\[
 \frac12 e^{-2C}\log2-\frac4C e^{-4C}>0.
\]
For example $\log2>2/3$ and $e^{2C}>12$ suffice. For row 0 the integral has modulus at most $2\sum m(n)e^{-Cn}/(Cn)\le2(11/40)/(C(1-11/40))<0.59$. At every nonpole the magnitude of the rational part is $3/(2|s(s-1)|)\ge3/4$. In particular no endpoint zero of $D_1$ interacts with the mass poles. The exclusion uses a direct inequality on the arithmetic coefficients independently of the sampling calculation.

### The sampled Gaussian identity

Let $\lambda$ be an arbitrary fixed complex point with $0<\Re\lambda<1$. Write $G_1(u)=e^{-u^2/2}/\sqrt{2\pi}$ and $\phi_t(s)=\exp((s-\lambda)^2/2+(s-\lambda)t)$ for $0\le t\le1$. For $i=0,1$ let $m_i(\rho)$ denote the multiplicity of a zero of $D_i$ at $\rho$, zero when absent. Take constants $\alpha_0,\alpha_1$ and put
\[
 A(n)=\alpha_0\Lambda_0(n)+\alpha_1\Lambda_1(n),\qquad
 \Lambda_i=(a_i)^{*-1}*\partial a_i,\quad \partial a_i(n)=a_i(n)\log n,
 \quad B(s)=\Gamma'(s)/\Gamma(s)-\log C.
\]
Define the continuous sample
\[
\begin{aligned}
 R_\lambda(t)={}&\alpha_0(\phi_t(0)+\phi_t(1))\\
 &+\frac{\alpha_0+\alpha_1}{2\pi i}\int_{(2)} B(s)(\phi_t(s)+\phi_t(1-s))\,ds\\
 &-\sum_{n\ge1} A(n)
 \big[n^{-\lambda}G_1(t-\log n)+n^{\lambda-1}G_1(t+\log n)\big].
\end{aligned}
\]
The exact expansion, absolutely convergent on this window, is
\[
 R_\lambda(t)=
 \sum_{\rho}(\alpha_0 m_0(\rho)+\alpha_1m_1(\rho))
       \phi_t(\rho).
 \tag{5}
\]
The summation uses distinct zeros in the union, counting each through its multiplicities. In particular $\alpha=(1,-1)$ removes the gamma term, and the nonzero prime-power coefficients in $A$ are exactly $3\log p$ at turn powers $p^j$ with $3\nmid j$. The desired DC term is $m_0(\lambda)-m_1(\lambda)$. A common zero with equal multiplicities is invisible. The choice $\alpha=(1,2)$ instead detects $m_0(\lambda)+2m_1(\lambda)$ and gives the field-coefficient table of [EllipseInverse30.combined](../../ellipse-inverse30/EllipseInverse30.lean). It detects every zero of either factor without cancellation, including coincidences. The gamma integral must then be retained. Treat the identification with an external number field as a separate local-to-global input, not as a premise of the filter argument.

**Proof and order estimates.** By the Euler polynomials and absolute convergence there are no zeros on $\Re s>1$, hence none on $\Re s<0$ by reflection. The entire functions $E_0(s)=s(s-1)D_0(s)$ and $E_1(s)=D_1(s)$ have maximum modulus at most $\exp(O(R\log(2R)))$ on $|s|\le R$ for $R\ge2$ by (4). Indeed their integrals have an exponential envelope times $v^{R+1}$, bounded by a constant times a gamma integral or an integer factorial. Jensen's formula on a disk about 2, with twice the requested radius and nonzero value at its center, bounds the zero count up to height $T$ by $O(T\log(2T))$, multiplicities included.

For clarity the contour shifts can be justified without assuming a bound on $1/F_i$ inside the strip. For large integers $N$ choose heights in each of $[N,N+1]$ and $[-N-1,-N]$ at least $N^{-3}$ from every zero ordinate. Excluded lengths are $O(N^{-2}\log N)$ by the count. Put $s_*=2+iT$ at such a height. There $\log |E_i(s_*)|\ge-O(N)$ from the Euler product lower bound and $|\Gamma(2+iT)|^2=(1+T^2)\pi T/\sinh(\pi T)$ by reflection. Divide $E_i$ by the product of $(s-\rho)/20$ over zeros within radius 8 of $s_*$ with multiplicity. On radius 9 the quotient is at most $\exp(O(N\log N))$ since each denominator has modulus at least $1/20$. The quotient has a holomorphic logarithm in the open disk of radius 8. Its real part is bounded above there by $O(N\log N)$ by the maximum principle, and at the center is at least $-O(N)$. Thus its derivative is $O(N\log N)$ on radius 4. One direct check is to subtract its center value, denote the result by $f$ with $\Re f\le M=O(N\log N)$ and $M>0$, and apply Schwarz to $f/(2M-f)$ on radius 8 followed by Cauchy's estimate on radius 6. Restoring the product adds $O(N^4\log N)$ on the horizontal segment from $-1$ to 2 by the chosen separation. The rational factors of $E_0$ are harmless there. This is more than enough for Gaussian decay, uniformly on $0\le t\le1$ at fixed $\lambda$.

Let $H(s)=\sum_i\alpha_i D_i'(s)/D_i(s)$. Its residues at zeros are the stated multiplicity combinations, and at 0 and 1 they equal $-\alpha_0$. Shift the integral of $H(s)\phi_t(s)$ from 2 to $-1$ using the preceding heights. Since $H(1-s)=-H(s)$, the right integral minus the left integral equals the integral over 2 of $H(s)(\phi_t(s)+\phi_t(1-s))$. On this line $H=(\alpha_0+\alpha_1)B-\sum A(n)n^{-s}$, by formal differentiation of the absolutely convergent Euler products. The gamma derivative grows at most logarithmically here, for instance by the series
$\Gamma'/\Gamma(s)=-\gamma+\sum_{n\ge0}(1/(n+1)-1/(n+s))$, splitting at $2+|\Im s|$. The two Gaussian integrals of $n^{-s}$ are $n^{-\lambda}G_1(t-\log n)$ and $n^{\lambda-1}G_1(t+\log n)$ by shifting their entire kernels to the imaginary axis in the variable $s-\lambda$ or $1-s-\lambda$. These operations are justified by absolute convergence and Gaussian decay. This gives (5).

**Arithmetic illustration.** The second part of [TaoCheck.py](TaoCheck.py) enumerates $Q_1$ on the original integer lattice to detect turn primes through 20,000 and includes every power with $3\nmid j$. In the difference channel at $\lambda=1/2$ the 786 terms gave $R(0)\approx0.03268756$ and $R(1)\approx-0.03137182$. The omitted arithmetic tail for $t\in[0,1]$ is bounded by $6\int_{20000}^\infty(\log x)x^{-4}\,dx<2.56\cdot10^{-12}$. Indeed for $u=\log n\ge9$, $(u-1)^2/2\ge(32/9)u$ and both prime weights include $n^{-1/2}$. This truncation bound excludes floating-point roundoff. The first part of the script is exact and the second is a diagnostic. In particular the nonzero reading at $t=0$ does not imply any zero at the target. The exclusion above proves that the DC multiplicity there is actually zero.

## Infinite tails, aliasing and conditioning

For $T\ge2$, keep the modes $|\Im(\rho-\lambda)|\le T$ other than $\rho=\lambda$. Let $m$ be the number of retained distinct points, so $m=O_\lambda(T\log(2T))$. Take
\[
 h_T=\frac1{4(1+T+m)},\quad z_\rho=e^{h_T(\rho-\lambda)},\quad
 P(Z)=\prod_{\rho\ {\rm retained}}(Z-z_\rho).
\]
The grid $0,h_T,\ldots,m h_T$ lies inside $[0,1]$. No retained point aliases to 1. In fact $|h_T(\rho-\lambda)|\le1/4$, and the exponential series shows $|1-z_\rho|\ge h_T|\rho-\lambda|/2$, $|z_\rho|<2$. The distance from the fixed $\lambda$ to all distinct other zeros is bounded below by some $\Delta_\lambda>0$, by discreteness, taking it at most 1. This is an existence statement unless a separation certificate is supplied. Equation (1) gives
\[
 \mathcal C(P)\le (6/(h_T\Delta_\lambda))^m
 \le \exp(O_\lambda(T\log^2(2T))).
\]
Even a prespecified grid is possible if an upper count $M(T)\ge m$ of order $O_\lambda(T\log(2T))$ is known. Substitute $M(T)$ for $m$ in the step and use the first $m+1$ of those samples. The polynomial still requires the finite nodes for recovery.

Uniformly on $[0,1]$, the omitted zero tail is $O_{\lambda,\alpha}(e^{-T^2/3})$. To check this, $|\phi_t(\rho)|\le e^{3/2}e^{-|\Im(\rho-\lambda)|^2/2}$, and the count above permits summation on intervals $T+j<|\Im(\rho-\lambda)|\le T+j+1$ with a polynomial factor. In particular even a tail point with $z_\rho=1$ is paid for. If sample errors are at most $\epsilon_T$, (1) proves
\[
 \left|\mathcal T_P(R_\lambda(kh_T))-
   (\alpha_0 m_0(\lambda)+\alpha_1m_1(\lambda))\right|
 \le\mathcal C(P)\left(\epsilon_T+
      O_{\lambda,\alpha}(e^{-T^2/3})\right).
 \tag{6}
\]
Here the notation on the left includes measurement error when present. Exact sample errors of zero, or $\epsilon_T\le e^{-T^2/3}$, give reconstruction error $O_{\lambda,\alpha}(e^{-T^2/4})$ eventually. With a certified total error below $1/2$, the real part can be rounded to recover the integer for either indicated real channel. With **unknown** nodes the same argument compares two admissible worlds by using the union of their retained nodes and their two tail errors, giving uniqueness from exact grids of increasing resolution under common count and gap bounds. This is not an algorithm for recovering missing nodes.

Keeping a fixed step $h$ would instead merge every point $\rho=\lambda+2\pi i j/h$ into the DC mode. Smoothing alone does not rule out that obstruction at fixed step. Conversely the shrinking step above prevents retained aliases even without damping, at a cost in noise sensitivity. For instance one mode approaching the target makes $|1-z_\rho|$ arbitrarily small, so a uniform conditioning claim across arbitrary $\lambda$ without a local separation input would fail. No bound in (6) asserts smallness of the grid readings themselves. The smooth Gaussian is not the compactly supported bump from Long. An independent observation or arithmetic inequality of sufficient precision would still be needed for zero exclusion outside the small directly proved window, and no original receiver inequality follows from reconstruction alone.

## Return to the Super Zeta zero order

In the Riemann variable $w=2s$, put $D(w)=\pi^{-w/2}\Gamma(w/2)\zeta(w)$. The same calculation gives a single-factor version of (5)–(6) with $A(n)=\Lambda(n)$, $B(w)=\frac12\Gamma'/\Gamma(w/2)-\frac12\log\pi$, pole corrections $\phi_t(0)+\phi_t(1)$ and target $\operatorname{ord}_{w=\lambda}\zeta(w)$. Indeed for $\Theta(v)=\sum_{n\ge1}e^{-\pi n^2 v}$ the one-dimensional Gaussian periodization gives $\Theta(v)+1/2=v^{-1/2}(\Theta(1/v)+1/2)$. Splitting its Mellin integral yields
\[
 D(w)=\frac1{w-1}-\frac1w+
 \int_1^\infty\Theta(v)(v^{w/2}+v^{(1-w)/2})\,dv/v .
\]
The two poles, reflection, growth estimate and contour bounds follow verbatim with $|\Gamma(1+iT/2)|^2=(\pi T/2)/\sinh(\pi T/2)$. On the open strip $0<\Re\lambda<1$ the prefactor $2\pi^{-w}(2^w-1)$ is holomorphic and nonzero, so the recovered multiplicity is exactly that of the corrected Super Zeta at $s=\lambda/2$. The factor of two in the coordinate does not change vanishing order. This treats the Riemann factor only. It does not replace the quadratic character or its $L$-function in $F_0$.

**Catalogue checks.** The loaded [difference_order](../../../L37/revision-work/lean-ideal73/SuperZeta/UnitSpectrum.lean#L64) supplies precisely this order identity at $0<\Re s<1/2$. Its [audit](Super2556840.json) found the path to reconstruction_order with 56,531 reached, no missing nodes and standard axioms in erh437. The first direct discovery user [GaussianSpectralTransfer.field_order](../../../L37/revision-work/lean/SuperZeta/GaussianSpectralTransfer.lean#L53) combines that order with two *other* analytic factors under FactorizationData. Its [audit](Super2558819.json) reached 57,234 with no missing and standard axioms. Neither a Gaussian factorization there nor its individual nonvanishing is substituted into the −23 proof.

The first cross-project bridge of the [pair-spectrum search](../../dottie-geometry/PairSpectrum.lean) was weights_swap using SuperZeta.Reciprocal.fixed_iff. With fold L P Q it transforms the fixed point equation after exchange and parameter negation. The multiplier and bend calculations then give fold (−L) Q P and equality of weights. The [full audit](PairAudit.json) found the required path over 19,249 nodes with no missing and standard axioms. This does not estimate an infinite residual or the spacing of sampled poles. History, equivalents and the prior search for “super zeta sampled” were also consulted. The results here are written and computational. The linked audits certify their named loaded dependency paths only, not these new arguments.

