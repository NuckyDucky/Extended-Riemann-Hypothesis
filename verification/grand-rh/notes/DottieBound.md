# A bound for the Δ cylinder from central binomial coefficients

[Definition of the score](Tower.md) · [Explicit formula](Energy.md) · [Elementary Lean proof](../DottieMajorant.lean)

## Result and scale

For the finite prime-pair statistic $T_N$ of [equation (1)](Tower.md), put

$$
 H(z)=\int_{1/2}^{3/2}e^{uz}\,du,\qquad A=H(1/2)=2(e^{3/4}-e^{1/4}).
$$

I use the symmetric powers of the level-one form Δ to prove

$$
 \boxed{\quad 0\le T_N\ll \frac{A^{2N}}{\sqrt N}\exp(-N^{1/3}/4).\quad}       \tag{1}
$$

The saving relative to $A^{2N}/\sqrt N$ beats every negative power of N. The right side still grows exponentially. The goal $T_N\le1$ for arbitrarily large N remains open in this work.

The main step concerns $L_j(s)=L(s,\mathop{\mathrm{Sym}}\nolimits^j\Delta)$ in unitary normalization. Write $n=j+1$, with $j\ge1$. For each nontrivial zero $\rho=\beta+i\gamma$ the argument gives

$$
 \boxed{\quad 1-\beta\ge \frac1{1872\, n\log(32(n+|\gamma|))}.\quad}            \tag{2}
$$

This includes real zeros. All constants below are for Δ.

The elementary inequalities supporting (2) are formalized. I give the analytic estimates on paper.

## 1. Balanced binomial coefficients

I use the normalized central binomial coefficients

$$
 B_k=4^{-k}{2k\choose k}.
$$

Their convolution gives exactly the geometric sum needed for the following majorant.

At $z=e^{i\theta}$, write $\chi_j=\sum_{r=0}^j z^{j-2r}$. The two bounds

$$
 |\chi_j|\le n,\qquad (1-x)|\chi_j|^2\le1,\qquad x=\cos^2\theta
$$

follow from the sum and from $\sin\theta\,\chi_j=\sin(n\theta)$. Both hold at the endpoints. Define

$$
 M=n^2,\qquad R_M(x)=\sum_{k<M} B_kx^k,\qquad V(x)=\tfrac32 R_M(x).
$$

The recurrence $2(k+1)B_{k+1}=(2k+1)B_k$ gives the generating series $(1-x)^{-1/2}$. Thus the first M coefficients of the square of $R_M$ all equal 1. The others are nonnegative. Put $G=1+x+\cdots+x^{M-1}$. For $0\le x\le1$,

$$
 |\chi_j|^2=|\chi_j|^2 x^M+(1-x)|\chi_j|^2G
        \le Mx^M+G\le2G\le2R_M(x)^2.
$$

Consequently $V\ge|\chi_j|$. The same recurrence gives

$$
 \sum_{k<M} B_k=2M B_M,\qquad (3M+1)B_M^2\le1,\qquad V(1)\le2n .
$$

The inequality follows by induction, since
$4(k+1)^2(3k+1)-(3k+4)(2k+1)^2=k$.

## 2. Paying less than one for the zeta pole

For $j>8$, take $W=x^4/B_4$ and two character expansions

$$
 A_j=WV=\sum_\ell a_\ell\chi_\ell,\qquad
 C_j=W\chi_j=\sum_\ell c_\ell\chi_\ell.
$$

We have $A_j+C_j\cos\phi\ge0$ for every pair of angles. The two arrays separately have nonnegative entries because $x=\chi_1^2/4$ and multiplication of the Laurent sums gives
$\chi_r\chi_s=\sum_{i=0}^{\min(r,s)}\chi_{r+s-2i}$.
This distinction matters when $\cos\phi<0$.

The expansion of W uses even indices through 8. Each has constant Laurent coefficient one, and the constant Laurent coefficient of $x^4$ is $B_4=35/128$. Thus the coefficients of W sum to one. Multiplication by $\chi_j$ gives $c_j=1,\ c_0=0$.

The coefficient of the **trivial character** of $x^m$ is the Laurent coefficient at $z^0$ less that at $z^2$, namely $B_m/(m+1)$. This is different from the constant Laurent coefficient. The pole contribution has an exact endpoint formula

$$
  (2k+1)\sum_{r=0}^{M-1}\frac{B_rB_{r+k}}{r+k+1}=4M B_MB_{M+k}.          \tag{3}
$$

Subtract the right side at M from its value at $M+1$ and apply the binomial recurrence twice. Both sides vanish at $M=0$. Hence

$$
 a_0=\frac{3}{2B_4}\frac{4M B_M B_{M+4}}9
     \le\frac{256}{315}<\frac56.
$$

Evaluation at $\theta=0$ counts dimensions, giving

$$
 \sum_\ell(a_\ell+c_\ell)(\ell+1)
   =\frac{V(1)+n}{B_4}\le\frac{3n}{B_4}<12n.
$$

All auxiliary indices are at most $2n^2+6$. The weighted sum of dimensions grows only linearly in n.

For $1\le j\le8$, put $h=2$ except for $j=2$, when $h=4$. Use

$$
 \frac{|1+\chi_h+e^{i\phi}\chi_j|^2}{4}
 =\underbrace{\frac{(1+\chi_h)^2+\chi_j^2}{4}}_{A_j}
  +\underbrace{\frac{(1+\chi_h)\chi_j}{2}}_{C_j}\cos\phi .
$$

Here $h\ne j$, $h$ is even and $h\le2j$. The same multiplication rule gives $a_0=3/4,\ c_0=0,\ c_j=1$. The total dimension is $(n+h+2)^2/4\le12n$, and the same maximum-index bound holds.

## 3. An exception-free region for the entire sequence

We use [Newton and Thorne, Theorem A](https://arxiv.org/pdf/1912.11261#page=2) for every positive power of Δ and [Thorner, §§3 and 6](https://arxiv.org/pdf/2002.10450#page=16) for the analytic normalization. Specifically all positive powers are cuspidal, with entire order-one completions, conductor one and no ramified finite prime. At p the roots are powers of $e^{i\theta_p}$ with $2\cos\theta_p=\tau(p)p^{-11/2}$. Splitting each complex gamma factor into real factors gives $\ell+1$ real shifts in $[0,11\ell/2+1]$ for $L_\ell$. Let $L_0=\zeta$.

Write $D_\ell=-L'_\ell/L_\ell$, $T=|\gamma|$, $\sigma=1+\eta,\ 0<\eta\le1$. The Euler series converge absolutely, so

$$
 0\le\sum_\ell\left(a_\ell D_\ell(\sigma)
                     +c_\ell\Re D_\ell(\sigma+i\gamma)\right).
$$

Indeed at $p^r$ we use $\theta=r\theta_p,\ \phi=r\gamma\log p$ with the common positive weight $(\log p)p^{-r\sigma}$. In particular the phase and the character both see the exponent r.

The real-part Hadamard identity derived in [the explicit formula argument](Energy.md) reads, for $\Re s>1$,

$$
 \Re D_\ell(s)=
 \sum_\mu \Re\frac{\Gamma_{\mathbb R}'}{\Gamma_{\mathbb R}}(s+\mu)
 -\sum_{\rho_\ell}\Re\frac1{s-\rho_\ell}
 +\mathbf1_{\ell=0}\Re\left(\frac1s+\frac1{s-1}\right).
$$

All zero terms have nonpositive sign, counted with multiplicity. At the selected zero in the shifted j summand the term is exactly $-1/(\eta+1-\beta)$. There is no shifted pole, including when $\gamma=0$.

Set $H_T=\log(32(n+T))$. In the gamma terms, $w=(s+\mu)/2$ has real part at least $1/2$, with
$|w|\le(11n^2+36+T)/2\le10(n+T)^2$.
By [DLMF 5.9.13](https://dlmf.nist.gov/5.9.E13),
$|\psi(w)-\log w|\le1/\Re w$, since $0\le(1-e^{-u})^{-1}-u^{-1}\le1$ for $u>0$. Thus each real gamma term is at most $(\log |w|+2-\log\pi)/2\le H_T$. The pole at 0 costs at most one. Dropping all remaining zero terms yields

$$
 \frac1{\eta+1-\beta}\le\frac{5}{6\eta}+X,\qquad X=13nH_T .
$$

Now take $\eta=1/(12X)$. The right side becomes $11X$, so $1-\beta\ge1/(132X)\ge1/(144X)$, as asserted in (2). This also rules out zeros on the right edge. Reflection handles the left edge.

The proof uses a finite linear combination of logarithmic derivatives. It requires no analytic continuation of a product to fractional powers. For comparison, see [Hoey, Iskander, Jin and Trejos Suárez, Theorem 4.5](https://academic.oup.com/qjmath/article/73/4/1189/6562642) and [Thorner, Lemma 6.3](https://arxiv.org/pdf/2002.10450#page=17). The point of (3) is control of the pole while charging the weighted total dimension.

## 4. Retaining height and degree in the energy

Let $E_{N,j}$ be the prime-only squared norm in [the tower argument](Tower.md). There $T_N=\sum_{j\ge1}2^{-j}E_{N,j}$. We need the location of each individual zero in the upper bound. Taking the supremum first would discard the saving in (2).

For $|x|\le1/2$ let $h_x(r)=H(x+ir)/H(x)$. This is the characteristic function of a probability density on $[1/2,3/2]$ bounded below by $e^{-1/2}$. Evaluate $1-|h_x(r)|^2$ as the integral of $1-\cos(r(u-v))$ against two independent copies. The lower density bound gives

$$
 |h_x(r)|^2\le1-e^{-1}\left(1-\mathop{\mathrm{sinc}}\nolimits^2(r/2)\right).
$$

This gives a uniform Gaussian bound near zero and a strict uniform gap on every closed set away from zero. The explicit integral for H also gives $h_x(r)=O((1+|r|)^{-1})$ uniformly. Consequently for all sufficiently large N

$$
 \int_{\mathbb R}(1+|r|)^4\log(3+|r|)|h_x(r)|^{2N}\,dr\ll N^{-1/2}.
$$

For example, outside a fixed neighborhood of zero retain eight powers for integrability and use the gap for all remaining powers.

Use the full transform of [Energy, equation (5)](Energy.md), with $x=\beta-1/2$. On its zero sum apply Cauchy–Schwarz with weights $(1+|\gamma-t|)^{-2}$, counting each repeated zero. The sum of these weights is $O(n\log(3+n+|t|))$ by [the unit-interval count](Tower.md). For the second factor integrate with $dt/(\pi(1+t^2))$. Since

$$
 \frac{1+\gamma^2}{1+t^2}\le2(1+|\gamma-t|)^2,\quad
 \log(3+n+|t|)\le\log(3+n+|\gamma|)+\log(1+|\gamma-t|),
$$

the last integral estimate applies separately to each zero. The gamma error decays exponentially with a common contour shift $1/4$. The [square and higher powers estimates](Tower.md) cost $O(n^2/\sqrt N)$ in squared norm. Combining the three norms gives

$$
 E_{N,j}\ll \frac{n^2\log^2(3+n)}{\sqrt N}
  +\frac n{\sqrt N}\sum_{\rho_j}
      \frac{\log(3+n+|\gamma|)}{1+\gamma^2}H(\beta-1/2)^{2N}.           \tag{4}
$$

The starting scale and implied constant are independent of the degree.

As a check on the Lean hypotheses, if all the zeros have $|x|\le b$ with $b\ge0$, then $H(x)\le e^{3b/2}$. Summing again with the unit count proves the upper estimate for $P_i(N)=2^{-j} E_{N,j}$, $j=i+1$, with $A_i=C2^{-j} n^2\log^2(3+n)$. For a single off-line zero at distance $x>0$, reflection and [the dominant profile argument](Energy.md) give limiting log growth of the norm at least $\log H(x)\ge x$. Squaring gives a rate at least $2x$, so the fixed weight still leaves $P_i(N)\ge e^{xN}$ eventually. These are written justifications for the two estimates required by [Cylinder.lean](../Cylinder.lean).

## 5. The three costs

On $[-1/2,1/2]$, $H(x)=e^x\sinh(x/2)/(x/2)$. The last factor is even and increases with $|x|$. Thus $H(\beta-1/2)/A\le e^{-(1-\beta)}$. Substituting (2) into (4) and writing $h=\log(32(n+|\gamma|))$, the two exponential factors to sum are bounded by

$$
 2^{-j}e^{-N/(936nh)}
 =2\cdot2^{-n/16}e^{15h/16}
    \exp\left(-\frac{15n\log2}{16}-\frac{15h}{16}-\frac{N}{936nh}\right).
$$

Apply the arithmetic–geometric mean inequality to the last three costs. Their sum is at least

$$
 3\left(\frac{(15/16)^2\log2}{936}\right)^{1/3}N^{1/3}>\frac{N^{1/3}}4
$$

for $N>0$, already with $\log2>2/3$. The unspent weights are summable. Indeed the unit count bounds the remaining double sum by a constant times

$$
 \sum_{n\ge2}2^{-n/16} n^2
 \sum_{k\ge0} \frac{(32(n+k+1))^{15/16}\log^2(4+n+k)}{1+k^2}.
$$

Use $n+k+1\le(n+1)(k+1)$ to separate the variables. The tail in k is bounded by a multiple of $k^{-17/16}\log^2(4+k)$. The first term in (4) is absorbed because $A>1$. This proves (1).

The three costs are the dyadic degree weight, the height decay in the cylinder norm and the width of the zero-free region. The saving is sublinear in the exponent. In particular (1) alone cannot exclude a zero at a fixed displacement strictly between zero and $1/2$.

## Verification boundary

[Lean](../DottieMajorant.lean) proves the binomial recurrence and convolution, the covering inequality given the two character bounds, the endpoint and dimension estimates, (3), the pole gap and the elementary last inequality in (2). The rest of this note uses written analytic arguments. In particular the automorphic input, the explicit formula and the asymptotic estimates are outside the Lean check.
