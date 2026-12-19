# Positive area on a short stretch of the prime cylinder

*Research note · 19 December 2026 · Nick Scott*

Let $W$ be the splitting field of $X^3-X-1$. I can recover the exponential growth rate of Liu's optimal correlation constant from the positive part of **one** reading on **every** sufficiently late stretch of the cylinder. I can also read it on the original fourth-power samples between $M$ and $M\log M$.

I use Liu's two-interval calculation, his growth result, and the positive density from the discriminant $-23$ calculation. The argument below uses neither a hypothesis on zero locations nor a tensor or spectral height inequality. The analytic proof is written. I state the bounds still needed for an independent proof at the end.

## The four readings

Write $\mathcal P$ for the primes where the cubic has three distinct roots. Put $\vartheta(x)=\sum_{p\le x,\ p\in\mathcal P}\log p$ and

$$
A(X)=\sum_{p\in\mathcal P}(X-p)_+\log p,\qquad
D(u)=e^{-3u/2}A(e^u)-e^{u/2}/12,\qquad
d_n=D(4\log n).
$$

At log position $u$ the old centered cylinder has reading

$$
S(u)=e^{-u/2}\{\lfloor e^u\rfloor-\lfloor e^u/2\rfloor
        -6[\vartheta(e^u)-\vartheta(e^u/2)]\}.
$$

These are its [centered split-prime cells](../../../../validation/dottie-score/dedekind-mixed-theta/DedekindCenteredPrimeArea.lean), away from integer cutoffs. I use $X/2<p\le X$ while the archive uses $X/2\le p<X$ on $m<X\le m+1$. The choices agree off those endpoints and give the same area. For an unramified Frobenius element $g_p$ let $c(g_p)$ be my original quaternion scalar, with values $(-2,0,1)$ on identity, swap and turn. Then $1+\operatorname{sgn}(g_p)-2c(g_p)=6\mathbf 1_{\mathcal P}(p)$. This is why the centered reading needs the rational and quadratic channels as well as the moving triangle. The prime $23$ has a repeated root and is absent from $\mathcal P$.

The other two continuous readings are

* $E_e(u)$, Liu's excess on his two intervals with the identity label, for fixed $0<\beta\le1/10$ and an admissible cutoff $K$ including the ramified prime. I put it equal to zero for $u\le\beta$.
* $P_\theta(u)$, the compact prime-only measurement with a fixed irrational $0<\theta<1$,
  $$
  \begin{aligned}
  P_\theta(u)&=\sum_{p>K}(1-\theta\mathbf1_{\mathcal P}(p))
     \frac{\log p}{\sqrt p}H(u-\log p)
     -(1-\theta/6)B e^{u/2},\\
  H(v)&=e^{-|v|/2}(1-e^{-(\beta-|v|)_+}),\qquad B=\beta(1-e^{-\beta}).
  \end{aligned}
  $$
  This uses the prime weight of [Liu, Theorem 12.3](https://arxiv.org/pdf/2612.28560#page=43) with the compact kernel from [his Lemma 7.1](https://arxiv.org/pdf/2612.28560#page=26).

For the theorem take any one of $S,E_e,P_\theta,D+1/6$ and call it $f$. Write $y_+=\max(y,0)$. Let $\alpha=\sup_\rho(\Re\rho-1/2)$ over nontrivial zeros of $\zeta_W$ and let $L_T=2\log T+O(1)$, with **any** bounded change to that half-width.

**Short windows.** For either sign and for every one of the four readings,

$$
\boxed{\displaystyle
\lim_{T\to\infty}\frac1T
 \log\!\left(1+\int_{T-L_T}^{T+L_T}(\pm f(u))_+\,du\right)
 =\alpha
 =\lim_{T\to\infty}\frac{\log(1+C(T))}{T}.}
$$

The rightmost equality is [Liu, Corollary 12.4](https://arxiv.org/pdf/2612.28560#page=45), which already gives limits for both $C(T)$ and $C_2(T)$. My comparison uses a fixed channel and its area near $T$. In particular the old cylinder sees the same rate at log width $4\log T+O(1)$. The cofinal-area criterion originally allowed a width proportional to $T$.

**Fourth powers.** Let $Y=\lfloor M\log M\rfloor$ and let $M$ run through integers tending to infinity. Then

$$
\boxed{\displaystyle
\lim_{M\to\infty}\frac{\log\!\left(1+
  \sum_{n=M}^{Y}\frac{(\pm(d_n+1/6))_+}{n}\right)}{\log M}
  =4\alpha.}
$$

The plus sign measures exactly the amount above the threshold in [the triangle test](Triangle.md). For this field the nontrivial irreducible Artin factors are entire. Thus [Liu, Theorem 12.2](https://arxiv.org/pdf/2612.28560#page=42) identifies $\alpha=0$ with $C(T)=o(T)$. This last implication is specific to the holomorphy input. A zero exponential rate alone cannot distinguish linear from sublinear growth in general.

## 1. Isolating one frequency with a dominated kernel

I use the [three positive factors](PositiveAverage.md#the-density) $k_0,k_1,k_2$, with $g=k_0*k_1*k_2$ divided by the mass of this convolution. Put

$$
\widehat k(z)=\int_\mathbb R e^{-zv}k(v)\,dv .
$$

The three transforms are the completed trivial, quadratic and standard factors at $1/2+z$, with the poles of the trivial factor removed. The completed field zeta uses the standard factor **twice**. To annihilate every distinct mode it suffices to include it once. The multiplicity in the logarithmic derivative is still the full field multiplicity.

Here is the extra step I needed. For **each** fixed zero $z_*$ of $\widehat g$, of order $r$, there is a complex kernel $h_*$ such that

$$
\widehat h_*(z)=\frac{\widehat g(z)}{(z-z_*)^r},\qquad
|h_*(v)|\le C_* g(v).
$$

The singularity is removable and the value at $z_*$ is nonzero. There is no assertion of a constant uniform in $z_*$.

To prove this I divide each of the three factors only as many times as its own order at $z_*$. For one division replace a function $k$ of transform zero there by

$$
h(v)=e^{z_*v}\int_{-\infty}^{v}e^{-z_*w} k(w)\,dw
    =-e^{z_*v}\int_v^\infty e^{-z_*w} k(w)\,dw .
$$

Then $h'-z_*h=k$. At each step use the integral leading to the nearer tail. Here are the tail details that justify repeating the operation. As $v\to+\infty$ the original $k_i(v)$ are comparable on both sides to $e^{a_i v-b_i e^{p_i v}}$, with

$$
(a_i,b_i,p_i)=(9/2,\pi,2),\quad(3/2,\pi/23,2),\quad
(1/2,2\pi/\sqrt{23},1).
$$

These follow from the first terms of the two theta series and the eta product, respectively. Evenness covers the other tail. For $v$ large and $w\ge0$ the ratio $k_i(v+w)/k_i(v)$ is bounded by a constant times $\exp((a_i-b_ip_i e^{p_i v})w)$. Its integral against $e^{|\Re z_*|w}$ is bounded uniformly for such $v$. Consequently an input dominated by $C k_i$ gives an output dominated by $C' k_i$. On a compact interval use continuity and strict positivity of the original $k_i$. Integration by parts now justifies the transform quotient. Until the last required division the next input still has transform zero at $z_*$. Convolving the resulting factors with the original normalization proves the claim.

The original factors and their first derivatives decay faster than every exponential, as do the divided factors by the differential equation. In particular

$$
g(v)\le C\exp(-c e^{|v|/2})\qquad(c>0).
$$

Indeed if $v=v_0+v_1+v_2$ then at least one of $2|v_0|,2|v_1|,|v_2|$ is at least $|v|/2$. Use half the corresponding exponential decay there and integrate the remaining factors. This also works for the first derivatives with different constants.

## 2. From a signed mode to positive area

First suppose a real reading has an expansion on the whole real axis

$$
f(u)=\sum_{z\in Z} a_z e^{zu}+O(1),\qquad
\sum |a_z|<\infty,\qquad 0<\Re z\le\alpha,
$$

with distinct $z$, each killed by $\widehat g$ and each $a_z\ne0$. For $\alpha>0$ assume the supremum of their real parts is $\alpha$. If $\alpha=0$ the sum is empty. Absolute convergence and the kernel tails justify integration term by term. Thus, for each fixed $z_*\in Z$,

$$
(g*f)(T)=O(1),\qquad
(h_* * f)(T)=a_{z_*}\widehat h_*(z_*) e^{z_*T}+O(1).
$$

This step never chooses a rightmost zero. Taking absolute values of the **single** surviving complex exponential removes the phase. Since $2(\pm f)_+=|f|\pm f$,

$$
2(g*(\pm f)_+)(T)\ \ge\
 C_*^{-1}|(h_* * f)(T)|-O(1)
 \ \ge\ c_*e^{\Re z_*T}-O(1)
$$

for some $c_*>0$. Both signs must occur in large amounts. A bounded signed average alone would not imply this.

The same reasoning works if the two displayed convolution formulas hold with a different nonzero coefficient and $|f(u)|\ll(1+|u|)^A e^{\alpha\max(u,0)}$. This is useful for the unsmoothed cylinder. Uniformly for $L_T=2\log T+O(1)$, the discarded integral is at most

$$
C(1+T)^A e^{\alpha T}
 \int_{|v|>L_T}(1+|v|)^A e^{\alpha |v|}g(v)\,dv
 \ll (1+T)^A e^{(\alpha-c')T}
$$

for some $c'>0$ depending on the bounded change in width. This error need not tend to zero. Choose $\Re z_*$ arbitrarily close to $\alpha$ **and larger than** $\alpha-c'$. After the subtraction, bounding $g$ by its supremum gives the asserted lower exponential rate for the unweighted integral. The growth bound gives the upper rate. When $\alpha=0$ the upper bound and nonnegativity of the logarithm suffice.

## 3. Which modes does each reading contain?

Use distinct $z=\rho-1/2$ with $\Re z>0$, and let $m_\rho$ denote the field multiplicity. The zeros of the completed field function are exactly those of the product of the three completed factors, with the standard factor repeated. In particular $\widehat g(z)=0$. The zero count in unit intervals is $O(\log(2+|\Im\rho|))$, so all the series below with quadratic denominator converge absolutely. I absorb central and left-hand modes into bounded remainders for positive arguments. For negative arguments extend by the definitions above. The retained positive modes are bounded there.

**The triangle.** Let $\Lambda_W(n)$ be the coefficient of $-\zeta_W'/\zeta_W$ and put $R(X)=\sum_n (X-n)_+\Lambda_W(n)$. The [integrated explicit formula](Triangle.md#checking-the-explicit-formula), with $b=1$ and the three factors taken with multiplicities $1,1,2$, gives

$$
R(X)=X^2/2-\sum_\rho\frac{X^{\rho+1}}{\rho(\rho+1)}+O(X\log(2X)),\qquad X\ge2.
$$

At an unramified first power the coefficient is $6\log p$ precisely at a completely split prime, and zero otherwise. At higher powers it lies between zero and $6\log p$. The Chebyshev bound for rational primes gives $\sum_{j\ge2}\sum_{p\le X^{1/j}}\log p=O(\sqrt X)$ by separating $j=2$ and using $O(X^{1/3}\log X)$ for the rest. The ramified prime contributes $O(\log X)$ before integration. Hence $R(X)=6A(X)+O(X^{3/2})$ and the coefficient of $e^{zu}$ in $D(u)+1/6$ is

$$
-\frac{m_\rho}{6\rho(\rho+1)}.
$$

The bounded error is enough for the exponent. The sharper prime-square term in the triangle argument is needed to prove a specific constant inequality at zero exponent.

**The two intervals.** Equation (22) in [Liu, p. 45](https://arxiv.org/pdf/2612.28560#page=45) gives the coefficient in $E_e$ as $-m_\rho W_\beta(z)/6$. Here

$$
W_\beta(z)=\prod_{\pm}\frac{1-e^{-(1/2\pm z)\beta}}{1/2\pm z}
$$

is the bilateral transform of $H$. It has no zero for $|\Re z|<1/2$. In the sum of $E_c$ over all six group elements the coefficient is $-m_\rho^{\mathbb Q}W_\beta(z)$, with ordinary zeta multiplicity zero if absent. The trivial factor is present in the field product. Subtracting $\theta E_e$ gives

$$
W_\beta(z)(\theta m_\rho/6-m_\rho^{\mathbb Q})\ne0.
$$

This last nonvanishing is where irrationality helps. At the first power this combination has exactly the coefficients of $P_\theta$. The differing main terms are bounded on $u>\beta$. Higher powers in the compact support cost $O(e^{-u/2}\sqrt{e^{u+\beta}})=O(1)$ by the same Chebyshev bound. This proves the required expansion for $P_\theta$.

**The original centered cylinder.** Put $r=\log2$. Direct differentiation of the finite hinges, away from the endpoints, gives

$$
S(u)=(\partial_u+3/2)\big[-6D(u)+6\,2^{-1/2}D(u-r)\big]+O(1).
$$

The error consists of rounding the two integer counts. For $u<0$ both counts vanish and the continuous term is bounded. At $u\ge0$ the absolute rounding error is at most $e^{-u/2}$. This is a local identity before taking any limit.

I convolve first and integrate by parts, moving the derivative onto $g$ or $h_*$. The bracket is locally absolutely continuous. The boundary terms vanish, and the bounded remainder in its expansion contributes a bounded amount because both kernels and their derivatives are integrable. The multiplier on the selected mode gives

$$
-6(z+3/2)(1-2^{-1/2-z})
\left(-\frac{m_\rho}{6\rho(\rho+1)}\right)
=\frac{m_\rho(1-2^{-\rho})}{\rho}\ne0.
$$

Thus the ordinary convolution is bounded and the divided convolution isolates just that mode. No pointwise differentiation of an infinite zero sum is used.

For the upper rate take the forward difference of $R$ over $h=\sqrt X$ and divide by $h$. It differs from $\sum_{n\le X}\Lambda_W(n)$ by $O((h+1)\log(2X))$ because the additional coefficients are individually bounded by $6\log n$. The main term gives $X+O(h)$. For $|\Im\rho|\le\sqrt X$, differentiate the individual power to bound its difference quotient by $O(X^{1/2+\alpha}/|\rho|)$. The reciprocal sum is $O(\log^2(2X))$. For higher ordinates use the two endpoints and $\sum_{|\Im\rho|>\sqrt X}|\rho(\rho+1)|^{-1}\ll\log(2X)/\sqrt X$. The original remainder costs $O(\sqrt X\log(2X))$. Removing higher powers now gives $6\vartheta(X)=X+O(X^{1/2+\alpha}\log^2(2X))$. This supplies the polynomial loss permitted in Section 2.

## 4. Fourth powers and the gaps between passes

For $a=n^4$, $b=(n+1)^4$, put $\Delta=b-a$. For $X\in[a,b]$ let $\ell$ denote linear interpolation between the two endpoints. A single hinge $(X-p)_+$ agrees with its chord unless $a<p<b$, and then its error is between zero and $\Delta$ in the direction chord minus hinge. With $B(X)=X^2/12-X^{3/2}/6$ set $F=A-B$. Then

$$
|F(X)-\ell F(X)|\le \Delta^2(\log b+1)
$$

since there are at most $\Delta$ integers in the cell, and $|B''|\le1$ for $X\ge1$. Dividing by $X^{3/2}$ and using $\Delta\le15 n^3$ bounds either signed positive part by a constant times

$$
(\pm(d_n+1/6))_++(\pm(d_{n+1}+1/6))_++\log(2n).
$$

The cell has log length at most $4/n$. Summing over $M\le n<Y$ costs a polynomial in $\log M$ in addition to a constant times the weighted sample sum. The interval $[4\log M,4\log Y]$ has center $T=2\log(MY)$ and half-width $2\log(Y/M)=2\log T+O(1)$. The continuous lower rate therefore transfers to both signs of the samples. The upper rate follows directly from $|D(4\log n)|\ll n^{4\alpha}$, and $T/\log M\to4$. The fourth-power result follows without a claim of exact quadrature.

### How long would a run of failures have to be?

Call $n$ good when $d_n\le-1/6$. For a gap from a good $a$ to a good $b$ with $a<b\le2a$, convexity of $A$ gives a simpler one-sided bound. At $a^4\le X\le b^4$,

$$
 A(X)-X^2/12\le (X-a^4)(b^4-X)/12
                  \le (b^4-a^4)^2/48 .
$$

As $b^4-a^4\le15a^3(b-a)$, the positive excess $(D(\log X)+1/6)_+$ is at most $5(b-a)^2$. Its positive area on this gap is at most $20(b-a)^3/a$. The loss in height is quadratic and the loss in area is cubic.

Here are three consequences when $\alpha>0$. All statements hold for **every sufficiently large** $M$, allowing any fixed positive slack in the displayed exponents.

1. Between $M$ and $Y$ at least $M^{1-o(1)}$ samples exceed the threshold. This follows by dividing the weighted lower bound by the largest possible summand $M^{4\alpha-1+o(1)}$.
2. Some consecutive run of failures inside that interval has length at least $M^{2\alpha-o(1)}$. To avoid boundary gaps use the inner interval $[2M,Y/2]$ in fourth-root coordinates, which changes the log half-width by a bounded amount. If the longest run $R_M$ is at least $M/4$ the assertion follows from $\alpha\le1/2$. Otherwise each point of the inner interval lies between good endpoints at distance at most $R_M+1$ and ratio at most two. The height bound gives area $O((R_M+1)^2\log\log M)$. Compare the lower rate from Section 2.
3. For a chain of good endpoints from $M$ to $Y$ with adjacent ratios at most two, the sum $\sum (b-a)^3/a$ over its successive gaps is at least $M^{4\alpha-o(1)}$. This estimate only requires the chosen endpoints to be good.

The [long-run argument](IntegerRuns.md#a-long-interval-of-one-sign) sharpens item 2 to $M^{1-o(1)}$ consecutive failures and an equally long run of passes when $\alpha>0$. It uses the growth estimate for $\vartheta$ as well as the lower area rate. In particular, an upper bound $M^{1-\varepsilon}$ on the longest run of failures on arbitrarily late blocks suffices for any one fixed $0<\varepsilon<1$.

Using only the chord estimate it is consequently enough, for example, to prove **arbitrarily late** intervals $[M,\lfloor M\log M\rfloor]$ with longest failure run $M^{o(1)}$. A different sufficient estimate is at most $M^{1-\varepsilon}$ bad indices on arbitrarily late such intervals, for one fixed $\varepsilon>0$. Neither estimate has been proved here.

## 5. Where this meets the original join

For any of the continuous readings take the two areas $P=\int f_+$ and $N=\int(-f)_+$ on the same interval. Their join is $J=\min(P,N)$. Then $P=J+(P-N)_+$. Because the short-window theorem holds for **both signs on the very same windows**, it also holds for $J$. This conclusion would not follow from separate limsup statements.

In particular for every fixed $\delta>0$ the last short window fitting inside $[U,(1+\delta)U]$ has center $T=(1+\delta)U-O(\log U)$. For example take $T=(1+\delta)U-3\log((1+\delta)U)$. Monotonicity under inclusion and the growth bound give

$$
\lim_{U\to\infty}\frac{\log(1+J[U,(1+\delta)U])}{U}
=(1+\delta)\alpha.
$$

On the centered cylinder each clipped cell has constant sign. The join of its individual signed cell areas is therefore this same $J$. Merging opposite signs inside a block before taking the join can discard area. The formula above uses the individual cells.

For this field it suffices to bound the **join alone** by $e^{\kappa U}$ on arbitrarily late windows of some fixed relative width for every $0<\kappa<1/2$. Indeed the displayed limit forces $\alpha=0$. Conversely at exponent zero the upper bound on $S$ gives polynomial area, including the join. The [relative readings and the degree-24 restriction](RelativeJoins.md) use different exponents.

The [coefficient-height dichotomy](../hankel/AdaptiveHeight.md) has a different normalization. A field failure there produces a fixed integer polynomial and a quadratic loss across every mask at all late stages. Here it produces both signs of exponential area in all late windows. These arguments identify the common obstruction. They give no effective conversion from the first bad polynomial to the first large area.

**Open arithmetic question.** Can the prime labels and their actual positions give a subexponential join on a cofinal sequence, or force good fourth-power samples close enough together? The short-window calculation tells me precisely what a failure would have to look like. It does not rule that failure out.
