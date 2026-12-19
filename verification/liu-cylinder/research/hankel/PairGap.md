# Two consecutive readings of the prime cylinder

*Nick Scott · 19 December 2026*

I get an arithmetic test with one real number per dyadic cutoff. In Liu's $S_3$ field I can prove a fixed upper bound through $2^{79}$ **stages**. Passing at arbitrarily large stages is still open. All stage indices $n,n_0$ are nonnegative integers.

## The test

Let $K$ be a number field. Use the finite prime sums in [PrimeComparison](PrimeComparison.md), keeping every ideal power $N\mathfrak q^k\le2^n$. Write $a_l^{[n]}$ for the difference of gamma and prime coefficients after applying the four-term stencil. Equivalently, take the coefficients $c_l$ of
$$
 \frac{g_K'}{g_K}(9/4-z)
 -\sum_{N\mathfrak q^k\le 2^n}
 \frac{\log N\mathfrak q}{N\mathfrak q^{2k}}
 \frac{\exp\big(k\log(N\mathfrak q)(3-\sqrt{9-4z})/2\big)}
      {\sqrt{9-4z}}.
$$
Take the analytic square root with value 3 at $z=0$. Compute through index $n+3$, then form the rows for $0\le j\le n$. Here $g_K$ is the gamma and discriminant factor in the squared coordinate, differentiated in its argument. The $l$th reading is
$$
 a_l^{[n]}=c_l-\tfrac{25}{4}c_{l+1}+13c_{l+2}-9c_{l+3}.
$$
Use a linear transformation followed by two finite binomial sums,
$$
\begin{aligned}
 b_j^{[n]}&=64^{-j}\sum_{l=0}^j\binom jl(-9/4)^l a_l^{[n]},\\
 c_j^{[n],*}&=\sum_{k=0}^j\binom{2j}{2k}b_k^{[n]}b_{j-k}^{[n]},\\
 G_n&=\sum_{j=0}^n(-1)^j\binom nj c_j^{[n],*}.
\end{aligned}
\tag{1}
$$
The notation $b_j$ records moment $2j$. Odd moments vanish. Every input in (1) comes from a finite prime cutoff, the discriminant and the signature.

**Dichotomy.** If $\mathrm{RH}(\zeta_K)$ holds, $G_n$ tends to a finite limit and is eventually strictly decreasing. If it fails, $G_n$ grows exponentially and is eventually strictly increasing. Consequently
$$
 \mathrm{RH}(\zeta_K)
 \quad\Longleftrightarrow\quad
 (\forall n_0)(\exists n\ge n_0)\ G_{n+1}\le G_n.
 \tag{2}
$$
The right side has no unspecified constants, choice of test polynomial, interval length or recovery strength.

For $W$ the splitting field of $X^3-X-1$, there is also a fixed threshold,
$$
 \mathrm{RH}(\zeta_W)
 \quad\Longleftrightarrow\quad
 (\forall n_0)(\exists n\ge n_0)\ G_n<1.
 \tag{3}
$$
For this field I prove below that $|G_n|<1$ throughout $0\le n\le2^{79}$. The proof of the large finite range uses the checked interval enclosures and analytic inequalities. It does not enumerate the primes through $2^{2^{79}}$. This upper bound and the eventual direction of change are different assertions.

## A calculation with the original nilpotent shift

The [Lean calculation](PairGapRecurrence.lean) uses a recurrence. Fix the cutoff and put
$$
 L_{0,l}=a_l^{[n]},\quad L_{1,l}=0,\quad
 L_{i+2,l}=\frac{L_{i,l}-(9/4)L_{i,l+1}}{64}.
$$
Then $L_{2j,0}=b_j^{[n]}$ and $L_{2j+1,0}=0$ by the binomial theorem. Start with the outer product $A_{ij}=L_{i,0} L_{j,0}$ on indices $0,\ldots,2n$. Let $N$ have ones just above the diagonal and zeros elsewhere. It satisfies $N^{2n+1}=0$. The shift on arrays is
$$
 {\cal D}A=NA-AN^\mathsf{T}.
$$
The two shifts commute. On symmetric arrays the difference is skew-symmetric. The operator $I-{\cal D}^2$ gives the actual four-term operation in the proof,
$$
 ((I-{\cal D}^2)A)_{ij}=A_{ij}-A_{i+2,j}+2A_{i+1,j+1}-A_{i,j+2}.
$$
Here the square means composition of the operator. An index outside the array contributes zero. The upper left entry of $(I-{\cal D}^2)^n A$ is exactly (1), since odd moments vanish and the even terms in ${\cal D}^{2j}$ have positive sign. At most $2n$ shifts occur, so zero padding never affects this entry.

The first application gives the area interpretation directly. For any real vector $v$ of length at least three, the upper left entry of ${\cal D}^2(vv^\mathsf{T})$ equals
$$
 2(v_0 v_2-v_1^2)=2\det\begin{pmatrix}v_0&v_1\\v_1&v_2\end{pmatrix}.
$$
This is twice the oriented area of the parallelogram of the two moment columns. Later steps use the same difference on a sum of products. To see exactly which areas enter, let $\ell_n(X^i)=L_{i,0}$. For integers $r,s\ge0$ with $r+s\le n$ put
$$
 P_{r,s}(X)=X^{r+2s}(1-X^2)^{n-r-s}, \qquad
 d_{r,s}=\binom nr\binom{n-r}s\,2^r(-1)^s .
$$
Expanding
$1-(X-Y)^2=(1-X^2)(1-Y^2)+2XY-X^2Y^2$
separates the $n$th power as $\sum d_{r,s}P_{r,s}(X)P_{r,s}(Y)$. Thus at a fixed cutoff the decrement from degree $n$ to $n+1$ is
$$
 2\sum_{r+s\le n}d_{r,s}
 \det\begin{pmatrix}
 \ell_n(P_{r,s})&\ell_n(XP_{r,s})\\
 \ell_n(XP_{r,s})&\ell_n(X^2P_{r,s})
 \end{pmatrix}.
$$
For this formula extend the moment list by one even entry at the same cutoff. To compare actual consecutive readings, also subtract the change at degree $n+1$ when the cutoff moves from $2^n$ to $2^{n+1}$. This last term retains all prime powers in the new shell. The signs $(-1)^s$ explain why a sum of oriented areas cannot be replaced by the sum of their magnitudes.

## 1. The full reading

Use the [moment identity](Spectrum.md) for $a_l$ with the prime cutoff removed. For each nontrivial zero put
$$
 \lambda=\frac1{9/4-(\rho-1/2)^2},\quad
 w=\lambda(1-9\lambda/4)(1-2\lambda)^2,\quad
 z^2=\frac{1-9\lambda/4}{64}.
$$
Then $a_l=\tfrac12\sum_\rho w\lambda^l$ over all zeros with multiplicity. Give each of the two square roots $z,-z$ mass $w/4$ for each occurrence of $\rho$, and merge identical atoms. Denote the resulting masses by $m_z$. They satisfy $m_{\bar z}=\overline{m_z}$. They are absolutely summable since the pole-cleared completed zeta has order one and the weight decays quadratically in the ordinate. Merging cannot cancel a nonzero weight, because $z^2$ determines $\lambda$ and hence $w$.

Writing $v=\rho-1/2$, we have $|9/4-v^2|^2-|v^2|^2=(9/4)(9/4-2\Re(v^2))>0$. Thus $|z|<1/8$. The two roots are real precisely when $v$ is purely imaginary. Indeed if $v^2$ is not real, $\lambda$ is not real. If $v$ is real and nonzero then $1-9\lambda/4<0$. This last case is essential for a possible exceptional real zero. At the center the weight vanishes harmlessly. The only other possible weight zeros would correspond to the removed poles.

The even moments of this measure are exactly the $b_j$ in (1) without a cutoff. On expanding the binomials, the full reading is
$$
 G_n^\infty=\sum_{z,z'}m_zm_{z'}\bigl(1-(z-z')^2\bigr)^n.
 \tag{4}
$$
For $x+iy=z-z'$ the basic identity is
$$
 |1-(x+iy)^2|^2=(1+y^2)^2-x^2(2-2y^2-x^2).
 \tag{5}
$$
The last factor is strictly positive. Let $b=\sup_z|\Im z|$ over nonzero masses. If $b>0$ it is attained, since the only accumulation points of the lifts at infinite ordinate are $\pm1/8$. The maximal modulus in (5) is $1+4b^2$, attained exactly when $z'=\bar z$ and $|\Im z|=b$. Each of these contributions is positive and has no oscillating phase. Dominated convergence, with majorant $|m_zm_{z'}|$ after normalization, gives
$$
 \frac{G_n^\infty}{(1+4b^2)^n}
  \longrightarrow \sum_{|\Im z|=b}|m_z|^2>0.
 \tag{6}
$$
When $b=0$, the maximum modulus in (5) is attained on the diagonal and the same limit holds. Two distinct atoms of positive mass exist, since there are noncentral zeros. On the critical line every nonzero mass is positive and for any fixed two distinct atoms $z,z'$,
$$
 G_n^\infty-G_{n+1}^\infty
 \ge m_zm_{z'}(z-z')^2(15/16)^n.
 \tag{7}
$$

## 2. The finite prime error

Let $M=\sum|m_z|$ and $E_n=\sup_{l\ge0}|a_l^{[n]}-a_l|$, extending the same coefficient formula to all indices. On the unit circle the prime generating function and the four-term stencil give
$$
 E_n\ll_K(n+1)2^{-3n/5}.
$$
Indeed $\Re(3-\sqrt{9-4z})/2\le(3-\sqrt5)/2<2/5$. The remaining factors are bounded there, independently of the coefficient index. The total log weight at each integer $k$ is at most $[K:\mathbb Q]\log k$, so integrate $(\log x)x^{-1-3/5}$ from the cutoff. The [sharper bound](s3-height/README.md) applies below.

Each coefficient change $b_j^{[n]}-b_j$ has absolute value at most $E_n(13/256)^j$. Also $|b_j|\le M(1/64)^j$. Expanding the change of a product costs at most $(2ME_n+E_n^2)(13/256)^j$ in each summand of the inner sum. Its binomial coefficients sum to at most $4^j$. Thus
$$
 |G_n-G_n^\infty|\le(2ME_n+E_n^2)(77/64)^n.
 \tag{8}
$$
The exponential base $(77/64)2^{-3/5}<77/96<15/16$ suffices even for (7). When $b>0$, (6) and (8) give $G_{n+1}/G_n\to1+4b^2>1$ and eventual positivity. This proves (2) independently of the finite count for $W$.

## 3. A bound through $2^{79}$ stages for $W$

Let $H=4096$. From the [quartic count](s3-height/Quartic.md) all zeros of absolute ordinate through $H$ lie on the line. The [tail mass calculation](s3-height/Variation.md#the-tail-mass-in-1) proves for the other zeros
$$
 \sum_{|\gamma|>H}|w|/2\le1/400,\qquad \Re w>0.
$$
For the first inequality use $|w|\le |w|^2/\Re w\le1.001/\gamma^2$. The full value $a_0$ is less than $13/25$ by the [enclosed Taylor calculation](s3-height/all_w.py). The total low mass is therefore at most $13/25$ and $M\le209/400$. If the field satisfies its critical-line condition then all the masses are positive and $G_n^\infty\le a_0^2<1$. Equation (8) and the opposite alternative in (6) prove (3).

For a high zero, $|\Im\lambda|\le|\gamma|^{-3}$ and $\Re\sqrt{1-9\lambda/4}\ge\sqrt{1-9/(4H^2)}>63/64$ for the branch with positive real part. Hence
$$
 |\Im z|\le\frac{9}{64(63/64)H^3}=\frac1{7H^3}.
$$
Use (5) and split (4) into low–low, mixed and high–high pairs. Their respective absolute amplification factors are at most $1,\exp(n/(49H^6)),\exp(4n/(49H^6))$. For $n\le2^{79}=128H^6$ we have $\exp(128/49)\le(98/97)^{256}<14$, by $1-x\le e^{-x}$ at $x=1/98$. Therefore
$$
 |G_n^\infty|
 \le (13/25)^2+2(13/25)(1/400)14+(1/400)^2 14^4
 <11/20.
 \tag{9}
$$
The mixed term uses 14. The high–high term requires its fourth power.

For $n\ge25$ use the sharper unit-circle estimate in [the prime tail proof](s3-height/README.md). The condition there is $t/3\ge136/25$ for each omitted term, which holds since $25\log2>408/25$. Multiplication by a monomial on the circle has modulus one, so the same bound is uniform in $l$. Integrating from the exact integer cutoff $2^n$ gives
$$
 E_n\le\frac{3\sqrt5}{2}\left(\frac{5n\log2}{3}+\frac{25}{9}\right)2^{-3n/5}
 \le4\left(\frac{7n}{6}+\frac{25}{9}\right)2^{-3n/5}.
$$
The last expression is below $1/250$ at 25. Even after multiplication by $(77/64)^n$ it decreases, since the successive ratio is at most $(26/25)(2/3)(77/64)<1$. As $(77/64)^{25}<103$, (8) and (9) yield
$$
 |G_n|<\frac{11}{20}+\left(2\frac{209}{400}+\frac1{250}\right)\frac{103}{250}<1.
$$

The [direct calculation](s3-height/dyadic_gap.py) covers $0\le n\le24$ with the same cutoff convention, including the prime at an endpoint. With Python 3.12 and `python-flint==0.9.0` run

```sh
python -B s3-height/dyadic_gap.py
```

The largest upper bound is below 0.276921. The last reading is enclosed near 0.165671512065. The script also compares every available [eight-term prime reading](Binomial.md) with the corresponding rotation of the finite prime coefficients. At each of 25 cutoffs it checks 21 indices. The 525 differences contain zero and have absolute upper bound below $10^{-48}$.

## Formal scope

The endpoint [field_iff](PairGapField.lean) uses the field's actual [finite prime moments](PairGapCut.lean). For that proof a weaker uniform tail already suffices,
$$
 |a_l^{[n]}-a_l|\le c_K(3/4)^n,\qquad c_K=5\,b_K(51/50,0)
$$
with $b_K$ the convergent prime-ideal series in [SquarePrimeTail](SquarePrimeTail.lean). The recurrence amplifies by $(77/64)^n$. Relative to $(15/16)^n$ the resulting bound decays at least as fast as a constant times $(77/80)^n$. The cutoff never depends on the zeros.

[PairGapNodes](PairGapNodes.lean) uses the zeros of the squared entire function with multiplicities. [PairGapOrbit](PairGapOrbit.lean) takes the two signs and the conjugates, so the measure gives real moments even before grouping equal sites. The [series identity](PairGapSeries.lean), [dominant pairs](PairGapLimit.lean) and [strict directions](PairGapDirection.lean) give (2). The corresponding all-field equivalence is `statement_iff`. The [numerical budget](PairGapBudget.lean) checks the real inequalities used in (9) with the low mass, high mass and analytic error estimate as inputs.

The separate [strict decrement calculation](s3-height/Decrease.md) gives $G_{n+1}<G_n$ at **every** $0\le n\le2^{66}$ in $W$. It uses integer sums over pairs of enclosing intervals and a sharper bound for early prime cutoffs.

For a clean replay use the [Lean 4.37 guide](../../../lean437/README.md) with [scope `pair-gap`](../../../lean437/scopes/pair-gap.json). The local stock kernel replay checked 4,887 declarations across 260 project modules. The import audit recorded 2,405 public theorem entries with 2,383 distinct names. It found no `OAI`, `OpenAI` or `Lib` import. The four reported endpoints use only `propext`, `Classical.choice` and `Quot.sound`.

## 4. The remaining arithmetic question

For $W$ the condition in (3) can replace the field statement in [Liu's split example](https://arxiv.org/pdf/2612.28560#page=42). The proof uses the available Artin holomorphy in this field only for that comparison. Equation (2) is a separate form of the target. It suffices that for every $n_0$ there is some $n\ge n_0$ with $G_{n+1}\le G_n$. Neither (8) nor (9) supplies such visits beyond all finite cutoffs. The exponential cost in (9) identifies exactly where the finite zero count runs out of force.
