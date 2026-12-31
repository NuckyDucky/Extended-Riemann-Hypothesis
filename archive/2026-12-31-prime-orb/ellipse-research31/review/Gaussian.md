# Value and slope of the two Gaussian form readings

31 December 2026. Independent written review. I use the two Euler rows of [Long](../../ellipse30/Long.md#L5), the theta calculation of [Tao](Tao.md#L65) and Nick Scott's [logarithmic shift and signed triangle](../../liu-list-living/main.tex#L2154). The shift is particularly useful because it removes the need to assume that a sequence of variances misses every tie. This note contains no new Lean check or zero-location theorem.

## 1. Precise statement

Write $a_0=(A+2B)/2,\ a_1=(A-B)/2$ for the positive-norm coefficients of the ordered representation counts, $F_i(s)=\sum a_i(n)n^{-s}$ on $\Re s>1$, and $\Lambda_i=a_i^{*-1}*(a_i\log)$. For fixed real $c=(c_0,c_1)$ define $\Lambda_c=c_0\Lambda_0+c_1\Lambda_1$. Take $T\ge2$, $d=T+\log T$, $v=\eta T$, $0<\eta\le1/2$, $g_v(x)=(2\pi v)^{-1/2}e^{-x^2/(2v)}$ and set
\[
 H_c(T,u)=\sum_{n\ge1}\frac{\Lambda_c(n)}n g_v(\log n-d-u)-c_0,\qquad
 P_c(T,\eta)=(H_c(T,0),\partial_uH_c(T,0)).
\]
The derivative holds the variance fixed and inserts $(\log n-d)/v$. Put
\[
 B(T,\eta)=e^{-d/2+v/8}=T^{-1/2}e^{(-1/2+\eta/8)T}.
\]
At a strip zero $\rho$ of either row let $m_i(\rho)$ be its multiplicity in that row, zero if absent, and $M_c(\rho)=c_0m_0(\rho)+c_1m_1(\rho)$. Call a point visible when $M_c(\rho)\ne0$.

| Choice of $c$ | Center to subtract | Visible points |
|---|---:|---|
| $(1,-1)$ | 1 | unequal orders in the two rows |
| $(1/6,1/3)$ | $1/6$ | every zero of either row |
| $(0,1)$ | 0 | zeros of $F_1$ |
| $(1,0)$ | 1 | zeros of $F_0$ |

The second row represents $\zeta_K=F_0 F_1^2$ after the field identification and division of its logarithmic derivative by six. At first unramified powers it counts exactly the identity class. The difference alone cannot detect a zero of equal order. The pair of channels $(1,-1),(0,1)$ detects the full union. These are assertions about orders and do not presume simplicity or disjoint zero sets.

**Criterion.** For any sequence $\eta_j\downarrow0$ in this range, the following statements are equivalent.

1. Every visible zero in the open strip lies on the critical line.
2. For infinitely many fixed $j$ the ratio $\|P_c(T,\eta_j)\|/B(T,\eta_j)$ is bounded along an unbounded sequence of $T$. The bound and sequence may depend on $j$. Integer $T$ suffice.
3. For each $\varepsilon>0$ there are infinitely many fixed $j$ such that at arbitrarily large $T$,
\[
 \|P_c(T,\eta_j)\|\le \exp\{(-1/2+\eta_j/8+\varepsilon)T\}.
\]

These equivalences persist when the sum is restricted to unramified first powers, with or without a further factor $1-1/p$. The pair uses a norm such as the Euclidean norm. A one-sided upper bound on signed coordinates or separately chosen sequences for the two coordinates is not this criterion. A single fixed positive $\varepsilon$ only bounds possible excursions. The condition on infinitely many fixed $j$ is significant because the proof does not assert uniform separation of leaders when $\eta$ varies with $T$.

## 2. Explicit formula and the leading pair

The [split theta integrals](Tao.md#L65) yield, for $C=2\pi/\sqrt{23}$,
\[
 D_i(s)=C^{-s}\Gamma(s)F_i(s)
 =\frac{r_i}{s(s-1)}+\int_1^\infty\Theta_i(x)(x^s+x^{1-s})\,\frac{dx}x,
 \quad r_0=3/2,\quad r_1=0,\quad
 \Theta_i(x)=\sum_{n\ge1}a_i(n)e^{-Cnx}.
 \tag{1}
\]
Reflection preserves the two orders individually, so any visible off-line zero produces a visible right-half-strip zero. The positive signed theta for $x\ge1$ gives $D_1(s)>0$ at real $s$ by (1). Indeed $a_1(1)=1$, $|a_1(n)|\le n$, and with $q=e^{-Cx}<2/7$ we have $\Theta_1(x)\ge q(2-(1-q)^{-2})>0$. In $0<s<1$ the mass integral has modulus at most $2q_0/(C(1-q_0))<1$ with $q_0=e^{-C}$, whereas the rational part has magnitude at least 6. Thus neither row has a real strip zero.

No boundary zero is needed as an additional hypothesis. The Euler table makes the logarithmic coefficients of $Z=F_0F_1^2$ nonnegative. The inequality $3+4\cos t+\cos 2t\ge0$ gives
$|Z(\sigma)^3 Z(\sigma+i\tau)^4 Z(\sigma+2i\tau)|\ge1$ for $\sigma>1$. The simple pole at 1 and regularity at $1+2i\tau$ exclude a zero at $1+i\tau$ for $\tau\ne0$. Reflection handles the other boundary of the completed functions. At zero $F_0$ has a finite nonzero value while $F_1$ has a simple zero.

Fourier inversion on $\Re s=2$ uses $z=s-1$ and the multiplier $(1,z)e^{zd+vz^2/2}$. The Dirichlet series is $-\sum_i c_i F_i'/F_i$. The pole at 1 supplies exactly $(c_0,0)$ and the residue at a strip zero is $-M_c$. Shifting to $\Re s=-1/2$ gives
\[
 P_c=-\sum_{\rho}M_c(\rho)(1,\rho-1)e^{(\rho-1)d+v(\rho-1)^2/2}
     -c_1(1,-1)e^{-d+v/2}
     +O_c(e^{-3d/2+9v/8}).
 \tag{2}
\]
The remainder is uniform for $v\ge1/2$. The order bound and horizontal contours in [Tao, proof after (5)](Tao.md#L119) apply unchanged. Specifically the entire functions $E_0=s(s-1)D_0,E_1=D_1$ grow by at most $\exp(O(R\log(2R)))$ on disks of radius $R$ by (1). Jensen gives $O(R\log(2R))$ zeros counted with multiplicity. Choose heights a distance at least $R^{-3}$ from zero ordinates in each unit range, so the logarithmic derivatives have polynomial bounds on the horizontal segments. The Gaussian suppresses these bounds. On the left line reflection uses the absolutely convergent line $\Re s=3/2$ and the gamma derivatives cost $O(\log(2+|\Im s|))$. Both the zero-at-zero and left-line terms are $o(B)$ uniformly for $1/2\le v\le T/2$.

For $z=\rho-1$, $\rho=\beta+i\gamma$, set
\[
 L_\eta(\rho)=\beta-1+\tfrac\eta2((1-\beta)^2-\gamma^2),\qquad
 a=\beta-\tfrac12.
\]
The absolute mode size divided by $B$ is
\[
 T^a\exp\{T[a(1-\eta/2+\eta a/2)-\eta\gamma^2/2]\}.
 \tag{3}
\]
If all visible points are on the line then (3) and the zero count give $P_c=o(B)$ for each fixed $\eta$ because there are no real strip zeros. Even an additional real zero on the line would give $O(B)$ and preserve the criterion.

Suppose a visible zero has $\beta>1/2$. For every sufficiently small fixed $\eta$, some rate exceeds $-1/2+\eta/8$ by a fixed positive amount independent of those $\eta$. Fix one such $\eta$. The maximizing visible rate exists, since the rate tends to $-\infty$ with the ordinate. Among the finitely many ties, take maximal $\beta$. The factor $T^{\beta-1}$ from Scott's [logarithmic shift](../../liu-list-living/main.tex#L2243) makes all other ties with smaller $\beta$ negligible. The remaining $\gamma^2$ is determined, leaving only one conjugate pair or one real point. The lower rates have a fixed gap and their tail is exponentially smaller by retaining $e^{L_\eta(\rho)}$ for summability against multiplicity times $1+|\gamma|$.

For the upper-half member $\rho_*$ of a leading pair, put $x=\beta_*-1$ and $\theta=\gamma_*(d+vx)$. Dividing (2) by $T^{x}e^{T L_\eta(\rho_*)}$ yields
\[
 -2M_c(\rho_*)\big(\cos\theta,\ x\cos\theta-\gamma_*\sin\theta\big)+o(1).
\]
The matrix taking $(\cos\theta,\sin\theta)$ to the displayed vector before the scalar has determinant $-\gamma_*$. Its smallest singular value is at least $|\gamma_*|/\sqrt{1+x^2+\gamma_*^2}$. Thus at a fixed variance parameter the pair has a positive lower bound on this scale for **all** sufficiently large $T$. A lone real leader gives the fixed nonzero vector $-M_c(1,x)$ instead. This proves the converse in both tests. The two-coordinate argument avoids taking a determinant of measured moments and does not require phase selection.

For the unshifted center $d=T$ the same proof works if the maximal visible rate is unique up to conjugation. This holds outside a countable exceptional set, since the rates are affine in $\eta$ and equality as affine functions forces equal real parts and equal absolute ordinates. The bare genericity argument does not justify an arbitrary prescribed sequence of $\eta$'s. The shifted proof covers every sequence.

## 3. Removing powers and recovering the exponent

The first-powers-only readings have a definite secondary term. Let $P_c^{\rm pr}$ restrict the sum to unramified rational primes, keeping the center $c_0$. For each fixed $\eta$ as above,
\[
 P_c^{\rm pr}=P_c-B\,(K_c,-K_c/2)+o(B),\qquad K_c=(2c_0+c_1)/2 .
 \tag{4}
\]
In particular $K_c$ is $1/2$ for the difference or for the signed row and $1/3$ for the normalized identity class. The same formula holds with the extra multiplier $1-1/p$.

For clarity set $y=\log n$. Completing the square gives
\[
 e^{-y/2}g_v(y-d)=B g_v(y-d+v/2),\qquad
 (y-d)/v=(y-d+v/2)/v-1/2 .
\]
Thus after division by $B$ the omitted powers have masses $\Lambda_c(n)/\sqrt n$ against a Gaussian centered at $d-v/2$. By Chebyshev and $|\Lambda_c(p^j)|\ll_c\log p$ these masses have bounded absolute sum on each unit log bin for $j\ge2$ together. Indeed the squares have bounded mass and all $j\ge3$ cost $O_c((1+y)e^{-y/6})$ on a bin beginning at $y$. A fixed prime's powers have summable absolute mass. The extra primary correction $1/p$ costs an absolutely summable $\log p/p^{3/2}$ in these units. The sum of the bin suprema of either Gaussian kernel, including the slope multiplier, is bounded uniformly for $v\ge1/2$, by its absolute integral plus total variation. This proves $P_c^{\rm pr}-P_c=O_c(B)$ uniformly for $1/2\le v\le T/2$ without any prime density theorem.

For (4) the square coefficients divided by $\log p$ are 2 in the mass row and $2,2,-1$ in the signed row in identity, swap and three-cycle order, since Frobenius is squared. Their averages are 2 and 1 by the class densities $1/6,1/2,1/3$. The fixed-field prime asymptotic and partial summation as in [Scott's missing-squares proof](../../liu-list-living/main.tex#L2226) therefore give limiting mass $K_c$ per unit of $y=2\log p$. The Gaussian and its product with the slope multiplier have total variation $O(v^{-1/2})$ for $v\ge1$. Replacing them on each bin by their bin averages costs $o(1)$ for fixed $\eta$. Their integrals are 1 and $-1/2$ respectively, giving (4). This finer limit uses a stronger input than the uniform upper bound. In particular **dropping powers is not an exponentially precise reconstruction** at arbitrary prescribed accuracy.

The [maximum over fixed widths](../../liu-list-living/main.tex#L2271) has a direct counterpart here. Set $\alpha_c=\sup(\{0\}\cup\{\Re\rho-1/2:M_c(\rho)\ne0\})$ over the open strip. For every integer-valued $J(T)\to\infty$ with $J(T)\le T$ put $\eta_j=1/(2j)$. Then
\[
 \lim_{T\to\infty}
 \frac1T\log\left(1+\max_{1\le j\le J(T)}
     \frac{\|P_c(T,\eta_j)\|}{B(T,\eta_j)}\right)=\alpha_c .
 \tag{5}
\]
The same limit holds for the prime-only variants. In (3) the term $a(1-\eta/2+\eta a/2)$ is at most $\alpha_c$ for both signs of $a$. The remaining suppression is at least $e^{-\gamma^2/4}$ in the sense that the absolute Gaussian factor is bounded above by this quantity. Hence the maximum costs $O_c(1+T^{1/2}e^{\alpha_c T})$. For $\alpha_c>0$ first take a witness arbitrarily close to the supremum and then a sufficiently large **fixed** $j$. Its rate loss can be arbitrarily small. The leading-pair proof at that fixed $j$ gives the lower limit, and (4) is unnecessary. No uniform lower bound for gaps between the competing zero rates is used.

## 4. Computing the full pair from the real center 2

Here $A>0$ is a requested absolute accuracy exponent, unrelated to the representation count. For all $1/2\le\eta T\le T/2$, the same $O_A(T)$ raw form coefficients and $O_A(T/\log T)$ **real Taylor coefficients at 2** of each entire $E_i$ suffice to recover both coordinates with absolute error at most $e^{-AT}$ for all sufficiently large $T$. For a fixed $\eta$ the inversion needs only bounded imaginary part. This is a data and truncation bound. It does not count arithmetic operations at fixed precision.

Start with the inverse integral on $s=2+it$ from §2, before its contour shift. The exponent has modulus $e^{d+v/2-vt^2/2}$. The logarithmic derivatives are uniformly bounded by the Euler products. The extra factor for the slope is $1+it$. Set $a_A=A+1+1/4$ and take $b_A$ fixed with $b_A^2/2>a_A+1$. The tail $|t|>b_A/\sqrt\eta$ is $O_A(e^{-(A+1/2)T})$ by integration of $(1+|t|)e^{-vt^2/2}$. In particular the required frequency window is fixed at fixed $\eta$ and at worst $|t|\le B_A\sqrt T$ uniformly, with $B_A=\sqrt2\,b_A$.

The integrand uses
\[
 -F_i'/F_i=
 \Gamma'/\Gamma-\log C
 +\mathbf1_{i=0}(1/s+1/(s-1))-E_i'/E_i.
 \tag{6}
\]
The gamma term cancels in the difference. The Euler products give $|F_i(2+it)|\ge\zeta(2)^{-2}$ since each local inverse has at most two roots in the Euler-factor convention of modulus one or zero. The identity $|\Gamma(2+it)|^2=(1+t^2)\pi t/\sinh(\pi t)$ then gives $|E_i|\ge\exp(-O_A(\sqrt T))$ on the entire window. Also $|E_i'/E_i|\ll\log(2+|t|)$ there by (6). Consequently errors $\le e^{-(a_A+\delta)T}$ in $E_i,E_i'$ for any fixed $\delta>0$ are sufficient. Division and integration incur only an additional subexponential loss beyond $e^{(1+1/4)T}$. The approximants have no zeros on this contour for large $T$ by the same lower bound.

To see how few real coefficients suffice, take a Cauchy circle about 2 of radius $R=T/(\log T)^2$. By (1) $\log\max|E_i|\le O(R\log R)=o(T)$. On $|s-2|\le B_A\sqrt T$ the tail beyond degree $K$ and its derivative are bounded by
\[
 \exp\left\{o(T)-K\left(\tfrac12\log T-O_A(\log\log T)\right)\right\}.
\]
One may take $K=\lceil (2a_A+\epsilon)T/\log T\rceil$ with any fixed $\epsilon>0$. For **fixed** $\eta$ the window is bounded, so the factor $1/2$ becomes 1 and $K=\lceil(a_A+\epsilon)T/\log T\rceil$ suffices. For that case one can also replace $a_A$ by $A+1+\eta/2$ throughout. This argument concerns Taylor coefficients of the entire functions. Expanding a logarithmic derivative to the same radius could fail due to poles.

All these coefficients come from real integrals at 2. The coefficient of $(s-2)^k$ in the integral in (1) is
\[
 \int_1^\infty\Theta_i(x)
 \left[x^2(\log x)^k+x^{-1}(-\log x)^k\right]\frac{dx}{x\,k!}.
\]
For $E_0$ multiply by $s(s-1)$ and add $r_0$. Truncate the theta sums to $n\le N$ and the integrals to $x\le V$, with both $N,V$ sufficiently large fixed multiples of $T$. To bound all resulting errors after evaluation, the sum of the absolute moment multipliers on $|s-2|\le B_A\sqrt T$ is at most $(x^2+x^{-1})x^{B_A\sqrt T}$, with one extra $\log x$ for a derivative and polynomial factors in $T$ for $E_0$. On $1\le x\le V$ the power $x^{B_A\sqrt T}$ costs $e^{o(T)}$. Thus $|a_i(n)|\le n$ makes the omitted theta tail $e^{-CN+o(T)}$. For $x\ge V$ the ratio $\log x/x$ decreases, so $B_A\sqrt T\log x=o(x)$ uniformly there. The remaining tail costs $e^{-CV+o(T)}$. This proves the stated accuracy after increasing the linear cutoffs. The finite integrals can be approximated with rigorous quadrature on compact intervals using the integrand derivatives and (6). This is not a claim of a fast bit algorithm or of a certified floating-point experiment.

For the *combined* channel recombining before estimating can also be done with a single entire product. The pole-removed completion $E_0 E_1^2$ has logarithmic derivative $E_0'/E_0+2E_1'/E_1$, and still satisfies the same type of growth and lower bounds. For the difference it is safer to evaluate $(E_0 E_1'-E_1 E_0')/(E_0 E_1)$ along the vertical line. Recombination cannot undo a common zero of equal multiplicity in that channel.

## 5. Optional first-prime recovery at fixed variance parameter

To get arbitrary exponential precision for a *prime-only* version, (4) is insufficient. The following extra calculation still uses $O_{A,\eta}(T)$ raw form norms for fixed $\eta$. I do not assert the smaller real Taylor count of §4 for this additional inversion.

For a class function $h$ let $D_h(s)$ sum $h(g_p^l)\log p\,p^{-ls}$ over $p\ne23$ and $l\ge1$, with $g_p$ a Frobenius representative. Write $P_h^{(1)}(s)$ for just $l=1$. Absolute convergence gives
\[
 P_h^{(1)}(s)=\sum_{k\ge1}\mu(k)D_{h^{[k]}}(ks),\qquad h^{[k]}(g)=h(g^k).
\]
Indeed the coefficient of power $l$ is multiplied by $\sum_{k\mid l}\mu(k)$. The functions $h^{[k]}$ have only finitely many possibilities and lie in the span of the three independent rows $1,(2,0,2),(2,0,-1)$ on the identity, transposition and three-cycle. Their series are obtained from $-\zeta'/\zeta,-F_0'/F_0,-F_1'/F_1$ after subtracting $\log23/(23^s-1)$ in each of the three rows. A correction $1-1/p$ takes the difference of $P_h^{(1)}(s)$ and $P_h^{(1)}(s+1)$. The extra universal zeta factor uses the ordinary one-dimensional theta identity in [Tao](Tao.md#L155).

In the bounded frequency window of §4 take $s=2+it$ or $3+it$. For $k\le L T/\log T$ use the split theta integrals directly at $ks$. The powers of $x$ cost at most $e^{O_L(T)}$ up to $x=O(T)$, and on the tail the linear decay dominates by choosing the upper cutoff sufficiently large depending on $L$. Both gamma factors $\Gamma(ks)$ and $\Gamma(ks/2)$ have reciprocals bounded for fixed frequency window by Stirling in a closed right-facing sector. Euler lower bounds remain uniform. For $k>L T/\log T$ use the ordinary Dirichlet sums through norm $T$ instead. The omitted total over such $k$ is bounded by a constant times $\sum_{n>T}(\log n)n^{-2\lfloor LT/\log T\rfloor}=e^{-2LT+o(T)}$. The entire tail $k>L'T$ costs $O(2^{-2L'T})$. Choose $L,L'$ large enough for the amplification in §4. All first-prime weights through norm $T$ are determined by the two Euler rows and the ordinary rational primes, so no new field data are required.

## 6. Independent numerical check and limits

For $T=4,\eta=1/2$ and the difference channel, I compared the real-center formula with direct enumeration. The first column uses $Q_1$ on the integer lattice to select the unramified turns and sums $3\log p$ at their powers $p^j$ with $3\nmid j$, including the weight $g_v/n$ and subtracting one. For the theta calculation I used both form counts through 50, the integral in (1) through 50 with 180 Gauss–Legendre nodes, and the vertical integral through $|t|=5.5$ with 260 nodes. Taylor coefficients were taken at 2 and the gamma terms canceled in (6).

| Computation | Centered value | Slope |
|---|---:|---:|
| Direct through 600,000 | 0.01231188093 | −0.01214102543 |
| Direct through 2,400,000 | 0.01231189168 | −0.01214098161 |
| Taylor through 20 in the integral | 0.01231172581 | −0.01214173028 |
| Taylor through 35 | 0.01231189171 | −0.01214098150 |
| Taylor through 55 | 0.01231189171 | −0.01214098150 |

These are floating-point diagnostics on one small input. I did not certify quadrature or roundoff there. The rates in §§2–4 are proved via the analytic estimates, rather than inferred from that example. The data reduction does not supply a uniform upper estimate for the exponentially small centered difference, the sign of Scott's prime triangle or the compact-support inequality in [Long (5)](../../ellipse30/Long.md#L106).

**Prior evidence.** I checked the current engine guide, live profile, Night prior and the [previous Gaussian and order review](Tao.md). Its audited order identity concerns the factor with coordinate $w=2s$. The two form rows in this note use $s$ itself. The earlier cross-project class-number bridge to OrbWinding.Price.principal_root gives a root from a principal-form representation. It supplies no Gaussian bound or Mellin continuation. The decisive earlier written lead is [Scott's rate separation](../../liu-list-living/main.tex#L2243), which also explains the fixed-width-first order of limits in (5).

