# Three Frobenius classes under one positive average

*Research note · 18 December 2026*

For the splitting field of $X^3-X-1$ I get a one-sided arithmetic inequality for every translate, using one explicit positive density $g$. Before removing the small primes the turn class gives equality. The identity and swap give strict inequalities. No assertion about the location of nontrivial zeros enters the proof.

**Scope.** This controls a particular average of Liu's centered pair kernel, uniformly for every list. The last section isolates the remaining unsmoothed term. The argument below is a written proof, not a Lean formalization.

## A pointwise inequality

Let $W$ be the splitting field, $G=S_3$, and $c$ an individual element of $G$. At $p\ne23$ write $a_{p,j}(c)$ for the probability that the $j$th power of a uniformly chosen Frobenius conjugate equals $c$. At $23$ take a Frobenius lift $F$, multiply $F^j$ by a uniformly chosen inertia element and then conjugate uniformly. This averages over the coset $F^j I$, including for even $j$. Put $M=\int e^{v/2}g(v)\,dv$. The inequality is

$$
\boxed{\quad
\sum_{p,\,j\ge1}\frac{\log p}{p^{j/2}}a_{p,j}(c)
   \big[g(x-j\log p)+g(x+j\log p)\big]
\ \le\ \frac M6(e^{x/2}+e^{-x/2}) .\quad}
$$

It holds for all real $x$. At a turn the left side is just the sum over primes where the cubic is irreducible, with $3\nmid j$ and coefficient $1/2$. At $23$ the inertia is a transposition subgroup, equal to its normalizer, so its turn weight vanishes. Deleting any primes preserves the inequality. Equality for the turn refers to the all-prime formula.

## The density

Use $\mathcal Lf(s)=\int_{\mathbb R}e^{-(s-1/2)x} f(x)\,dx$. Write $\chi=(\frac{\cdot}{23})$ for the quadratic character and $\rho$ for the standard representation. Set

$$
\begin{aligned}
k_0(x)&=e^{x/2}\sum_{n\ge1}(4v_n^2-6v_n)e^{-v_n},\quad v_n=\pi n^2 e^{2x},\\
k_1(x)&=2e^{3x/2}\sum_{n\ge1}n\chi(n)e^{-\pi n^2e^{2x}/23},\\
k_2(x)&=e^{x/2}\eta(i e^x/\sqrt{23})\eta(i\sqrt{23}e^x),\\
g&=\frac{k_0*k_1*k_2}{\int_{\mathbb R}(k_0*k_1*k_2)(x)\,dx}.
\end{aligned}
$$

The three functions are even by the ordinary Jacobi transformation, the odd quadratic theta transformation (Gauss sum $i\sqrt{23}$), and $\eta(i/y)=\sqrt y\,\eta(iy)$, respectively. For the first apply $\partial_x^2-1/4$ to $e^{x/2}\sum_{n\ge1}e^{-v_n}$, which kills the extra terms in the Jacobi transformation. Each factor and all its derivatives decrease faster than exponentially at both ends.

All are strictly positive. For $x\ge0$ the first series has positive terms. For the second, $\chi(1)=\cdots=\chi(4)=1$. Writing $u=\pi e^{2x}/23$, the absolute tail starting at five divided by the first term is at most

$$
\int_4^\infty t e^{-u(t^2-1)}\,dt=\frac{e^{-15u}}{2u}<0.48.
$$

The third factor is positive by the eta product. These facts make $g$ an even probability density. It and its derivatives are $O(\exp(-c e^{|x|/2}))$ with possibly different $c>0$, by distributing $x$ across the three convoluted variables. Indeed $2|x_0|,2|x_1|,|x_2|$ cannot all be smaller than $|x|/2$ when $x_0+x_1+x_2=x$.

For $r=0,1,2$ put $L_r=\zeta,L(s,\chi),L(s,\rho)$ respectively. Then $A_r=\mathcal L k_r=d_r L_r$ with

$$
d_0(s)=\frac{s(s-1)}2\pi^{-s/2}\Gamma(s/2),\quad
d_1(s)=(23/\pi)^{(s+1)/2}\Gamma((s+1)/2),\quad
d_2(s)=(\sqrt{23}/(2\pi))^s\Gamma(s).
$$

Compute first with the opposite exponent, using evenness, and integrate the series for $\Re s>1$. For the standard factor the classical identification is [Ng, Example 3.5.6, PDF page 55](https://www.cs.uleth.ca/~nathanng/RESEARCH/phd.thesis.pdf#page=55), with the weight-one form $\eta(z)\eta(23z)$ attached to this cubic. See also [Serre's discussion of the cubic and its prime coefficients](https://www.college-de-france.fr/media/jean-pierre-serre/UPL9140953003901187132_14___Lectures_on_N_X.pdf#page=16). Thus $A_r(s)=A_r(1-s)$, and $G(s)=\mathcal Lg(s)=\prod A_r(s)/\prod A_r(1/2)$.

## The cancellation before estimating anything

For $r=0,1,2$ write $\chi_r$ for the trivial, sign and standard characters, using standard trace $(2,0,-1)$ here. For $p$ unramified, character orthogonality gives

$$
6a_{p,j}(c)=\sum_r\chi_r(c)\chi_r(\operatorname{Frob}_p^j).
$$

At the ramified prime use the trace on inertia invariants, since averaging over inertia is projection onto those invariants. This convention yields nonnegative coefficients even there.

The one-sided prime series with the shift $x-j\log p$ in channel $r$ has transform $G(s)(-L'_r/L_r)(s)$ for $\Re s>1$. The useful identity there is

$$
G(s)\frac{-L'_r}{L_r}(s)
=G(s)\frac{d'_r}{d_r}(s)
 -\frac{A'_r(s)\prod_{q\ne r}A_q(s)}{\prod_q A_q(1/2)}.
$$

The right side continues across the strip $1/2\le\Re s\le 3/2$ with the only pole at $s=1$ for $r=0$, of residue $G(1)=M$. The second term is entire even where several factors vanish. Integration by parts in the three densities gives arbitrary polynomial decay on vertical lines uniformly on this strip, also for the derivatives. The gamma logarithmic derivatives grow at most logarithmically away from the displayed pole. Inverse transformation and shifting from $3/2$ to $1/2$ therefore give the residue $Me^{x/2}$ in the trivial channel. Adding the value at $-x$ supplies the other half of the main term.

On the central line the entire derivative product is odd under $s\mapsto1-s$. It cancels in this addition. The rational log derivatives of $s(s-1)$ cancel by the same symmetry. Consequently the excess (left minus right of the boxed inequality) equals

$$
\frac16\sum_{r=0}^2\chi_r(c)\,T_rg(x).
$$

Here $T_r$ has Fourier multiplier $d_r'/d_r(s)+d_r'/d_r(1-s)$ at $s=1/2+it$. The rational factors have already canceled. The [gamma duplication formula](https://dlmf.nist.gov/5.5#E5) gives $T_0+T_1=T_2$. Thus the three excesses in order are exactly

$$
\boxed{\quad \tfrac12 T_2g,\qquad \tfrac16(T_0-T_1)g,\qquad 0.\quad}
$$

## The two signs

The [digamma integral](https://dlmf.nist.gov/5.9#E16) gives

$$
(T_0-T_1)g(x)=-\log(23)\,g(x)-
\frac12\int_0^\infty
\frac{e^{-u/4}-e^{-3u/4}}{1-e^{-u}}
[g(x+u/2)+g(x-u/2)]\,du<0.
$$

For $T_2$ it gives

$$
T_2g(x)=2\left(\log\frac{\sqrt{23}}{2\pi}+\psi(1/2)\right)g(x)
+\int_0^\infty\frac{2g(x)-g(x+u)-g(x-u)}{2\sinh(u/2)}\,du.
$$

The second difference removes the apparent singularity. I bound it using the curvature of $k_2$. Set $v=2\pi e^x/\sqrt{23}$ for $x\ge0$. In the two sums below take $w=nv,23nv$ for every $n\ge1$, counting overlaps with multiplicity. Put

$$
S=\sum_w\frac{w}{e^w-1},\qquad D=\sum_w\frac{w^2}{4\sinh^2(w/2)}.
$$

Logarithmic differentiation of the eta product gives

$$
\frac{k_2'}{k_2}=\frac12-v+S,\qquad
\frac{k_2''}{k_2}=(1-v+S)^2-\frac34-D .
$$

The function $(w/(2\sinh(w/2)))^2$ decreases and its integral on $(0,\infty)$ is $2\zeta(2)=\pi^2/3$, by expanding $e^{-w}/(1-e^{-w})^2$. Hence $D\le(1+1/23)\pi^2/(3v)\le4\pi/\sqrt{23}$. Evenness and positive convolution give

$$
g''\ge-Cg,\qquad C=\frac34+\frac{4\pi}{\sqrt{23}}.
$$

For $f(u)=g(x+u)+g(x-u)$ we have $f'(0)=0$ and $f''+Cf\ge0$. In the variation-of-constants formula the sine kernel $\sin(\sqrt C(u-t))/\sqrt C$ is nonnegative for $0\le t\le u\le\pi/\sqrt C$. Therefore $f(u)\ge2g(x)\cos(\sqrt C u)\ge(2-Cu^2)g(x)$ on this interval. This argument works at every $x$.

Split at $u=3/4$. Use $2\sinh(u/2)\ge u$ below the split and $f(u)\ge0$ above it. With $\psi(1/2)=-\gamma-2\log2$ this yields

$$
\frac{T_2g(x)}{g(x)}
\le 2\left(\log\frac{\sqrt{23}}{2\pi}+\psi(1/2)\right)
+\frac{9C}{32}+2\log\coth(3/16)<0.
$$

For a check without numerical quadrature use $C<3.38$, $\sqrt{23}/(2\pi)<0.765$, $\coth(3/16)<5.4$ and $\gamma>H_{10}-\log11>0.52$, where $H_{10}$ denotes the tenth harmonic sum. The exponential series gives $e^{3/8}>16/11$ and $e^{2.4}>11$. Combining the logarithms and using $\log u\le u-1$ bounds the displayed constant by $2(0.765\cdot5.4/4-1)-1.04+3.38\cdot9/32=-0.023875$. This finishes both signs.

## What this does for Liu's lists

Use [Liu's definitions in §§2 and 7](https://arxiv.org/pdf/2612.28560#page=26) and the notation of [the prime-square calculation](PrimeLists.md). Let

$$
\mathcal K_c(x)=\sum_{p>K,j\ge1}\frac{\log p}{p^{j/2}}a_{p,j}(c)
[H(x-j\log p)+H(x+j\log p)]-\frac B6(e^{x/2}+e^{-x/2}).
$$

Here $K\ge23$. The original centered quadratic form is exactly $\frac12\sum_{i,k} b_i b_k\mathcal K_{\tau_k\tau_i^{-1}}(t_k-t_i)$, including its diagonal. Convolving the pointwise result with $H\ge0$ uses $\int H(v)e^{v/2}\,dv=B$. Hence $(g*\mathcal K_c)(x)\le0$ for every $c,x$. The main term also gets averaged, acquiring the factor $M$. Multiplying by nonnegative $b_i b_k$ and summing gives the one-sided inequality for any list.

In fact $|(g*\mathcal K_c)(x)|\ll e^{-|x|/2}$. In the digamma formula the local part is controlled by rapidly decreasing derivatives, and the far translation kernels decay at least as $e^{-|x|/2}$. For each of the finitely many omitted primes, put $h=g*H$ and bound $|h(v)|\le C'e^{-|v|}$. Splitting the geometric sum at $j=\lfloor |x|/\log p\rfloor$ gives the same decay. Separation therefore gives an $O(E)$ bound in absolute value after summing all pairs.

Let $P_{1,g}$ denote one half of the corresponding double sum of the first-power train only with $H$ replaced by $g*H$. For $v_a=\sum_{\tau_i=a}b_i$ the resulting first-prime cancellation is

$$
P_{1,g}-M\,M_{\rm Liu}(f)
=-\frac{\kappa}{2}\sum_{a,b\in G}v_a v_b\,\nu(ba^{-1})+O_{K,\beta}(E).
$$

Indeed convolution by $g$ preserves the square constant because $\int g=1$. It preserves summable row errors by separation, or directly by the double-exponential tails and the uniform summable shell bounds in [PrimeLists.md](PrimeLists.md). This is an estimate for the signed average, not an average of positive parts.

## What remains

The untreated contribution is the same list form with $\mathcal K_c-g*\mathcal K_c$ in place of $\mathcal K_c$. It suffices and is necessary to bound its positive part by $o(T)E$ uniformly. The averaging cannot simply be inverted with a bounded inverse. If $G(1/2+z)=0$, convolution by $g$ annihilates $e^{zx}$. In particular an off-line exponential oscillation from one of the three factors would be invisible to this average. The proof does not assume such an oscillation exists. It explains why the averaged sign does not settle [Theorem 12.2](https://arxiv.org/pdf/2612.28560#page=42).

[Numerical cross-check](check_filter.py) · [Checks and scope](Checks.md). The check independently computes the Frobenius labels by modular polynomial arithmetic and compares the prime and gamma sides for the full train against $g$ and for $\beta=0.1$, $K=23$ against $H*g$. The check uses floating point. A [second paint](Paint.md) detects growing modes.
