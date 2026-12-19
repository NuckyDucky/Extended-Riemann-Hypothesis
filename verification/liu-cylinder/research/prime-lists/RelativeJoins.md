# What the quaternion join sees

*Research note · 19 December 2026 · Nick Scott*

The sign of a dyadic window can oscillate. The [old planimeter](../../../ordered-mass-cylinder/minimal-compositum/MinimalCompositumPlanimeter.lean) records two nonnegative quantities. I get an asymptotic distinction between them. **The join of the individual signed cells suffices for the cofinal test.** The positive part of their signed sum can disappear on arbitrarily late windows even in the case of a growing mode.

I give a written proof here. The argument applies to this specific cubic and the degree-24 field built from it. It uses explicit positive kernels for four twists. I do not assume a critical-line result.

## Keep the quadratic field in view

Let $W$ be the splitting field of $X^3-X-1$, $F=\mathbb Q(\sqrt{-23})$, $L=W(\zeta_{12})$ and $B=F(\zeta_{12})$. For a prime $p\ne23$ the triangle in the quaternion construction reads

$$
c(g_p)=-\operatorname{tr}\rho(g_p)\in\{-2,0,1\},
$$

where $\rho$ is the standard two-dimensional representation of $S_3$. Write $[w](u)$ for $e^{-u/2}\sum_{e^u/2<p\le e^u} w(p)\log p$, ignoring the finitely many ramified primes for the fields in use. Put $I_D(p)=\mathbf1_{p\ \mathrm{splits\ completely\ in}\ D}$. Then on all sufficiently late windows

$$
\begin{aligned}
S_{W/F}&=[2I_F-6I_W]=2[c],\\
S_{L/B}&=[8I_B-24I_L]=8[\mathbf1_{p\equiv1\bmod12}c],\\
S_W&=S_F+S_{W/F},\\
S_F(u)&=e^{-u/2}(\lfloor e^u\rfloor-\lfloor e^u/2\rfloor)-2[I_F](u).
\end{aligned}
$$

Here $S_W$ is the [centered cylinder](ShortWindows.md#the-four-readings). On an identity, swap or turn the differences $2I_F-6I_W$ are $-4,0,2$. Complete splitting in the cyclotomic factor adds exactly the congruence condition. The [field calculation](../../../ordered-mass-cylinder/minimal-compositum/MinimalCompositumScore.lean) and [relative cell definition](../../../../validation/dottie-score/dedekind-mixed-theta/DedekindRelativeNonsplitArea.lean) use this sign. In particular, adding the quadratic reading must precede taking positive parts.

Write $\chi_1=1$, let $\chi_3,\chi_4$ be the real primitive characters of conductors 3 and 4, and let $\chi_{12}=\chi_3\chi_4$. The only possible nontrivial abelian intersection of $W$ with $\mathbb Q(\zeta_{12})$ is $F$, which ramifies at 23. Thus the Galois group of $L$ is a direct product. By the regular representation and Artin formalism,

$$
\frac{\zeta_W}{\zeta_F}=L(s,\rho)^2,\qquad
\frac{\zeta_L}{\zeta_B}=\prod_{d=1,3,4,12} L(s,\rho\otimes\chi_d)^2.
$$

For either pair $E/D=W/F,L/B$ let $m_\lambda$ be the multiplicity of a nontrivial zero $\lambda$ in this **quotient**, and let $\alpha_{E/D}=\sup(\{0\}\cup\{\Re\lambda-1/2\})$ over these zeros. The factors are entire as recalled below. Shared zeros of the upper and lower fields are counted by the multiplicity difference. No bound for the zeros of the base field is required.

## The claim

Take $S=S_{E/D}$, $\alpha=\alpha_{E/D}$. Write $P[U,V]=\int_U^V S_+$, $N[U,V]=\int_U^V(-S)_+$ and

$$
J=\min(P,N),\qquad R=(P-N)_+,\qquad P=J+R.
$$

For either pair, the areas $P,N,J$ each have the same rate

$$
\lim_{T\to\infty}\frac{\log(1+J[T-w_T,T+w_T])}{T}=\alpha,\qquad
w_T=\begin{cases}
\log T+O(1)&(W/F),\\
4\log T+O(1)&(L/B).
\end{cases}
$$

There is a second version for the original windows. For every fixed $\delta>0$ and $V=(1+\delta)U$,

$$
\lim_{U\to\infty}\frac{\log(1+J[U,V])}{U}=(1+\delta)\alpha,
$$

again with the same answer for $P$ or $N$. In contrast, the positive signed net $R$ has lower rate zero and upper rate $(1+\delta)\alpha$. If $\alpha>0$, it actually vanishes at arbitrarily large starts.

In the interior $m< e^u<m+1$ of a cell the prime list is fixed. Values at integer cutoffs do not affect the integral. Clipping this cell to the window gives signed area $a_m$ by multiplying its score by the integral of $e^{-u/2}$ over the clipped interval. Thus

$$
J=\tfrac12\left(\sum_m |a_m|-\left|\sum_m a_m\right|\right).
$$

This is exactly the first component of `railBudgets` on the restricted cylinder for late starts. Grouping cells of opposite sign before taking absolute values can change this quantity.

## A positive kernel for each twist

Set $N_0=23$. I use the weight-one form

$$
f(z)=\eta(z)\eta(23z)=\sum_{n\ge1}a_n e^{2\pi i n z}.
$$

Its level is 23, its character is $(\frac{\cdot}{23})$, and its series is $L(s,\rho)$. See [Ng, Example 3.5.6, PDF page 55](https://www.cs.uleth.ca/~nathanng/RESEARCH/phd.thesis.pdf#page=55). For $d=1,3,4,12$ put

$$
f_d(z)=\sum_{n\ge1}\chi_d(n)a_n e^{2\pi i n z},\qquad
k_d(v)=e^{v/2} f_d\left(\frac{i e^v}{d\sqrt{N_0}}\right).
$$

The index here denotes **conductor**. In particular $k_1$ here is the eta factor called $k_2$ in [the three-factor density](PositiveAverage.md#the-density).

**Evenness.** For $d=1$ the eta transformation gives $f(-1/(N_0 z))=-i\sqrt{N_0}z f(z)$. For the other conductors and each unit $a\bmod d$ choose $b$ with $N_0ab\equiv-1\bmod d$. The matrix

$$
\begin{pmatrix}
(1+N_0ab)/d & a\\ N_0b & d
\end{pmatrix}
\in\Gamma_0(N_0)
$$

takes $-1/(N_0(z+b/d))$ to $a/d-1/(N_0d^2z)$. Since $(\frac{d}{23})=1$, modularity followed by the eta transformation gives

$$
f(a/d-1/(N_0d^2z))=-i\sqrt{N_0}d z f(z+b/d).
$$

Now $-N_0\equiv1\bmod d$, so $a\mapsto b$ permutes units and $\chi_d(b)=\chi_d(a)$. Multiply by $\chi_d(a)$, sum, and divide by the nonzero Gauss sum of the primitive character. This gives $f_d(-1/(N_0d^2z))=-i\sqrt{N_0}d z f_d(z)$, exactly evenness of $k_d$. Its Mellin integral therefore gives

$$
\int_\mathbb R e^{-(s-1/2)v}k_d(v)\,dv
=\Gamma(s)(d\sqrt{N_0}/(2\pi))^s L(s,\rho\otimes\chi_d).
$$

Indeed after reversing $v$, termwise integration is valid for $\Re s>1$. At primes dividing $d$ the twist has no inertia invariants because $\rho$ is unramified there. At 23 the twisting character is unramified. Thus this is the full twisted series. Evenness and rapid decay at both ends give entire continuation of the completed product.

**Positivity.** By evenness take $v\ge0$ and set $q=\exp(-2\pi e^v/(d\sqrt{23}))$. Divide the series by its leading $q$. Euler's pentagonal number theorem gives a sum indexed by pairs $j,k$ of generalized pentagonal numbers. The exponent is $j+23k$ and each coefficient before collection has magnitude at most one, multiplied by $\chi_d(1+j+23k)$. A majorant for one unsigned pentagonal series is

$$
A(q)=1+q+q^2+q^5+q^7+q^{12}+q^{15}+q^{22}+q^{26}
      +q^{35}/(1-q^5).
$$

Indeed the successive gaps starting at 35 are at least five. For $d=1$ positivity is immediate from the product. For $d=3,4$ the contributions at $j=1,2$, $k=0$ are nonnegative since $a_2=a_3=-1$. The rest after the leading one has absolute error bounded, after setting aside those terms, by

$$
A(q)A(q^{23})-1-q-q^2<0.4\quad(0<q\le0.73).
$$

For $d=12$ and $k=0$, the only indices $0<j<35$ surviving the conductor are 12 and 22. Thus the error after the leading one is at most

$$
q^{12}+q^{22}+\frac{q^{35}}{1-q^5}+A(q)(A(q^{23})-1)<0.876
\quad(0<q\le0.9).
$$

Both majorants have nonnegative coefficients. Substitution at the rational endpoints proves the strict bounds. The limits on $q$ follow from $\pi>3.14$ and $\sqrt{23}<4.8$. The [rational check](check_short_windows.py) includes these inequalities. This proves strict positivity even for the conductor-12 factor. Each $k_d(v)$ is asymptotic at $+\infty$ to $e^{v/2}\exp(-2\pi e^v/(d\sqrt{23}))$, with the other tail given by reflection.

## Recovering the two areas

For $W/F$ take just the conductor-one kernel. For $L/B$ convolve the four kernels, each once. Normalize the result $g$ to mass one. If $l$ is the number of kernels, then $g(v)\ll\exp(-c e^{|v|/l})$ for some $c>0$, also for its derivative with a possibly smaller constant. Each completed factor is positive for real $s$ by its integral. In particular no mode has frequency $\lambda-1/2=0$.

For each fixed $z_*=\lambda_*-1/2$ with $\Re z_*>0$, divide the transform of $g$ by $(z-z_*)^r$ where $r$ is the order of **that transform** there. The [dominated division argument](ShortWindows.md#1-isolating-one-frequency-with-a-dominated-kernel) gives a kernel $h_*$ bounded in absolute value by $C_*g$. It kills every other mode and has a nonzero transform at the selected one.

To justify the use of these kernels with the prime cells, take the signed coefficients $b(n)=\Lambda_D(n)-\Lambda_E(n)$ of the two logarithmic derivatives, where $\Lambda_A$ denotes the coefficients of $-\zeta_A'/\zeta_A$. Write

$$
Q(X)=\sum_n(X-n)_+b(n),\qquad H(u)=e^{-3u/2}Q(e^u).
$$

The integrated explicit formula for the two fields has the same main term $X^2/2$. Subtract first. By the quotient identities the remaining nontrivial zeros have precisely the stated multiplicities, so

$$
 Q(X)=\sum_\lambda m_\lambda\frac{X^{\lambda+1}}{\lambda(\lambda+1)}
      +O(X\log(2X)),\qquad X\ge2 .
$$

The formula also follows by applying the [integrated contour argument](Triangle.md#checking-the-explicit-formula) to the twisted factors above. In particular $H(u)=\sum_{\Re z>0}m_\lambda e^{zu}/(\lambda(\lambda+1))+O(1)$, with $z=\lambda-1/2$, on the whole real axis. This series is absolutely convergent for fixed $u$. For negative $u$ the positive modes are bounded and $Q(e^u)=0$.

There is a direct upper estimate for the difference. The forward difference of $Q$ over $h=\sqrt X$, divided by $h$, approximates $\sum_{n\le X}b(n)$ to $O((h+1)\log(2X))$ because $|b(n)|\le32\log n$ for $n\ge2$. There is no need for monotonicity. The [low and high ordinate estimates](ShortWindows.md#3-which-modes-does-each-reading-contain) at $\sqrt X$ give $O(X^{1/2+\alpha}\log^2(2X))$ for the difference quotient using only the quotient zeros. Removing ramified primes and higher powers costs $O(\sqrt X)$ in the sum by Chebyshev's bound. Therefore $|S(u)|\ll (1+|u|)^2 e^{\alpha\max(u,0)}$.

Put $r_0=\log2$. First powers away from ramification are exactly the desired relative score. The same removal estimate gives almost everywhere

$$
 S(u)=(\partial_u+3/2)\big[H(u)-2^{-1/2} H(u-r_0)\big]+O(1).
$$

The sign here follows from taking the lower field first in $b$. Move the derivative onto each kernel before integrating the series. The surviving multiplier is $m_\lambda(1-2^{-\lambda})/\lambda$, which is nonzero. Thus $g*S=O(1)$, while $h_* * S$ is a nonzero constant times $e^{z_*u}$ plus a bounded error. The [two-sign argument](ShortWindows.md#2-from-a-signed-mode-to-positive-area) now works with $w_T=l\log T+O(1)$. It proves the short-window rates for $P,N,J$. For the proportional version take $T=V-(l+1)\log V$ and use inclusion for the lower bound and the pointwise estimate for the upper bound.

## Why the positive signed net alone can miss growth

Suppose $\alpha>0$. For $t\ge0$ integrate the last derivative identity from zero to $t$. Inserting the absolutely convergent series for $H$ gives

$$
F(t)=\int_0^t S(u)\,du
=\sum_{\Re z>0}\frac{m_\lambda(1-2^{-\lambda})}{\lambda z}e^{zt}+O(1+t).
$$

The coefficients are absolutely summable by the zero count and discreteness near the center. Extend $F$ by zero to the left, where the series is bounded. The same probe works with an $O(1+|t|)$ remainder. For either sign and every $0<\sigma<\alpha$ there are arbitrarily large $t$ with $\pm F(t)\ge e^{\sigma t}$. Indeed the positive and negative areas of $F$ in the short windows both have rate $\alpha$ and their lengths are $O(\log T)$.

Choose $\sigma>\alpha/(1+\delta)$. At $U=t/(1+\delta)$ the term $F(U)$ is exponentially smaller along those sequences. Hence $F(t)-F(U)$ is negative along one sequence and positive of exponent arbitrarily close to $\alpha$ in $t$ along the other. Taking the positive part proves both assertions about $R$. At $\alpha=0$ the polynomial bound gives both logarithmic rates zero.

## The cofinal question

For every $0<\kappa<1/2$ ask for some fixed $\delta>0$ and arbitrarily large $U$ such that

$$
J[U,(1+\delta)U]\le e^{\kappa U}.
$$

By the limit this is equivalent to $\alpha_{E/D}=0$. Indeed at positive exponent choose $\kappa<\alpha_{E/D}$. At zero exponent all positive, negative and net budgets are polynomial on every such fixed-width family. This recovers the [simultaneous condition](../../../ordered-mass-cylinder/minimal-compositum/MinimalCompositumPlanimeter.lean) for the degree-24 example from the join alone. The analogous test with only $R$ always passes.

The restricted join controls the four standard twists, including the untwisted one. To reach Liu's full cubic splitting field one must also control $\zeta_F$. Alternatively one can stay with the centered $S_W$ from the start. In either approach the independent arithmetic upper bound for arbitrarily late windows remains open.
