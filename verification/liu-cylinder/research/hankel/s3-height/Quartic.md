# A two-offset count for the splitting field of $X^3-X-1$

*Nick Scott · 19 December 2026*

I can account for all zeros of each of the three completed factors of the field through $|\Im s|\le4096.5$ using opposite signs and a positive rational function. The calculation uses the prime powers through $4096$, a bounded arithmetic tail and interval evaluations of three Fourier integrals. I use this count in the [polynomial estimate](Variation.md).

The proof below is written. [QuarticProbe.lean](QuarticProbe.lean) checks the algebra of the rational function and its two thresholds. [quartic_w.py](quartic_w.py) evaluates the sums and the Fourier integrals with Python 3.12 and `python-flint==0.9.0`. It uses no table of zeros.

## What I counted

Put $s=1/2+w$. Write $Q_0(w),Q_1(w),Q_2(w)$ for the completed factors $P_0,P_1,I$ of the [field calculation](README.md#2-arithmetic-input-and-regularization) evaluated at this $s$. The first includes $s(s-1)$. The sign character is $\chi(j)=(j/23)$. The standard factor comes from $\eta(\tau)\eta(23\tau)$, as in [Dokchitser and Dokchitser, p. 1327](https://msp.org/ant/2013/7-6/ant-v7-n6-p02-s.pdf#page=4) and [Ng, Example 3.5.6](https://www.cs.uleth.ca/~nathanng/RESEARCH/phd.thesis.pdf#page=55). Up to a nonzero constant, the completed field reading is $Q_0 Q_1 Q_2^2$.

| Factor | Positive brackets through $4096.5$ | Largest upper bound on the remainder, rounded up | Integer attaining it |
|---|---:|---:|---:|
| Trivial | 3,573 | 0.178931 | 2,450 |
| Sign | 5,617 | 0.226664 | 1,066 |
| Standard | 9,191 | 0.316878 | 3,838 |

Each bracket contains exactly one simple zero of its factor. None straddles the upper boundary. The count with field multiplicities is $27{,}572$ at positive ordinates through $4096.5$. The corresponding count through $4096$ is $27{,}566$. Every factor is nonzero at the center. I make no claim that different factors have distinct zeros. In particular, the field counts the standard factor twice.

## Why a missing zero would cost too much

Each $Q$ is real, even, entire of order at most one and zero-free for $|\Re w|>1/2$. These statements follow from the Mellin transforms below, the Euler products and reflection. In particular the bounds on the kernels give $\log\max_{|w|\le R}|Q(w)|=O((R+1)\log(R+2))$ by the gamma integral. Pairing opposite zeros in the Hadamard factorization cancels the linear exponential factors, and evenness removes the remaining linear exponential. The paired logarithmic derivative converges locally normally away from zeros since $\sum_\rho |\rho|^{-2}<\infty$ in the centered coordinate.

Use the two offsets
$$
D(t)=\Re\frac{Q'}{Q}(1+it)-\frac12\Re\frac{Q'}{Q}(2+it).
$$
For roots $\pm v+i\gamma$ with $v\ne0$ put $y=(t-\gamma)^2$ and $b=v^2$. The average contribution per root is
$$
R(1)-R(4),\qquad
R(u)=\frac{y+u-b}{(y+u-b)^2+4yb}.
$$
Indeed the sum of the two readings at offset $a$ is $2aR(a^2)$ before the subtraction. The real parts at large ordinates are absolutely summable. Grouping points at the same ordinate is therefore legitimate. For a root on the line the single contribution is $3/((1+y)(4+y))$.

For $0\le b\le1/4$ the difference is positive, since
$$
 (y+1-b)(y+4-b)>4yb.
$$
If $y\le1/4$ then $R(1)\ge1/(1+y)$ by $b(1-3y-b)\ge0$, and $R(4)\le4/15$. Thus a reflected pair costs at least $16/15$. A single line zero costs at least $48/85$.

At each integer $0\le t\le4096$ subtract a lower bound for one zero per certified sign change. Use both signs of the ordinates. For each bracket I use the endpoint further from $t$ and retain only brackets whose left endpoint lies within 16 of $t$. Omitted terms are positive. The table gives strict upper bounds below $48/85$. Any extra zero in the stated range, including another copy of a root in a counted bracket, has a nonnegative ordinate up to reflection and is within $1/2$ of a tested integer. This contradicts the remainder bound. No count by the argument principle is required.

## Computing the right side from primes

Write $z=3/2+it$. From the following three functions take the real part of $A(z)-A(z+1)/2$, using the digamma function $\Psi$,
$$
\begin{aligned}
 A_0(z)&=1/z+1/(z-1)+(\Psi(z/2)-\log\pi)/2,\\
 A_1(z)&=(\log(23/\pi)+\Psi((z+1)/2))/2,\\
 A_2(z)&=\log(\sqrt{23}/(2\pi))+\Psi(z).
\end{aligned}
$$
For $n=p^j\le4096$ subtract
$$
 \operatorname{tr}_f(p,j)\log p\,(1-1/(2n))\,n^{-3/2}\cos(t\log n).
$$
The traces of the powered Frobenius in the three factors are $(1,1,2)$ at the identity, $(1,-1,0)$ at a transposition and $(1,1,-1)$ at a three-cycle. At 23 the inertia invariants give $(1,0,1)$. The cubic splitting test and the special prime are described in [the finite calculation](README.md#4-stages-below-10). This is where the three-phase scalar $(-2,0,1)$ enters with a minus sign on the standard character.

I add the absolute weights for $4096<n\le65536$ to the radius. For integer $m$, the log weights of the prime powers in $(m,2m]$ sum to at most $\log\binom{2m}{m}\le m\log4$ by the factorial valuation formula. The rest is bounded by
$$
  \frac{\dim(f)\log 4}{\sqrt{65536}(1-1/\sqrt2)}.
$$
The three total radii are below $0.041874,0.041872,0.052373$. In particular the verification of $D(t)$ never uses a zero location.

## Constructing the sign brackets

With $\psi,\phi,f$ as in the [Mellin calculation](README.md#entire-function-bounds) I use the bilateral transforms $Q(w)=\int_\mathbb R K(u)e^{wu}\,du$. On $u\ge0$ the kernels are
$$
\begin{aligned}
 K_0(u)&=2e^{u/2}\sum_{j\ge1}(4v_j^2-6v_j)e^{-v_j},
         \qquad v_j=\pi j^2e^{2u},\\
 K_1(u)&=2e^{3u/2}\sum_{j\ge1}j\chi(j)e^{-\pi j^2e^{2u}/23},\\
 K_2(u)&=e^{u/2}\sum_{j\ge1}a_j e^{-2\pi j e^u/\sqrt{23}}.
\end{aligned}
$$

Here $a_j$ are the coefficients of the weight-one form. For the first kernel, put $A(u)=e^{u/2}\psi(e^u)$. The Jacobi identity gives $A(-u)=A(u)+\sinh(u/2)$, so $2(A''-A/4)$ is even. Two integrations by parts on the whole real axis initially for $\Re w>1/2$ give exactly the factor $s(s-1)$. The odd quadratic theta and eta transformations give evenness of the other two kernels. Their Mellin integrals follow by $y=e^u$. All three formulas extend holomorphically across $|\Im u|\le1/2$ by normally convergent series and reflection.

For $x=|\Re u|$, use the series at $u$ or $-u$ with real part $x$. Put $E=e^{p x}$. The following constants bound the part past term $J\ge0$ after multiplication by $e^x$,
$$
 e^x |K_{>J}(u)|\le k\exp(-a(J+1)^p E).
$$

| Factor | $p$ | $a$ | $k$ |
|---|---:|---:|---:|
| Trivial | 2 | 3/4 | 600 |
| Sign | 2 | 1/30 | 600 |
| Standard | 1 | 1/2 | 6 |

For the first two put $y=j^2E$. Since $\pi\cos 1>3/2$ and $\pi\cos 1/23>1/15$, the bounds for a single term are
$$
 120y^3 e^{-3y/2}\le480e^{-3y/4},
 \qquad 2y^{5/4}e^{-y/15}\le56e^{-y/30}.
$$
These follow by maximizing the remaining power times an exponential. Sum using $j^2\ge(J+1)^2+3(j-J-1)$. For the standard factor, the two local eigenvalues have modulus at most one, hence $|a_j|\le\sum_{d\mid j}1\le j$. Now $y=jE$ and $2\pi\cos(1/2)/\sqrt{23}>1$, so a term costs at most $y^{3/2}e^{-y}\le1.16 e^{-y/2}$. A geometric sum gives the last row. The helper reconstructs each coefficient used from both the pentagonal expansion and the local factors.

### Three errors in the sampled transform

Each shifted line has $L^1$ norm at most $2ke^{-a}/(pa)<20000$. Shifting to the appropriate edge gives $|Q(i\xi)|\le20000e^{-|\xi|/2}$. Poisson summation applies by rapid decay, also for derivatives on smaller strips. For mesh $h=2\pi q/m$ the trapezoid sum at frequency $t$ includes the translates $t+2\pi j/h$. At $|t|\le T'$ the cost of all nonzero translates is at most
$$
 \frac{40000 e^{T'/2}}{\exp(\pi/h)-1}.
$$

Retain $|l|<n$ in the trapezoid. At each retained sample the code chooses $J$ so that $a(J+1)^p e^{p|l|h}>L$ with the recorded threshold `threshold`. The combined series truncation costs at most $h(2n-1)k e^{-L}$. For the omitted samples put $E=e^{pnh}$. Counting the first term and bounding the rest by the integral gives
$$
 2k e^{-aE}\bigl(h+1/(paE)\bigr).
$$
The calculation adds these three errors to the Arb rounding enclosures before deciding signs.

I use $T'=4112$ and $q=12$. The regular frequencies are $j/12$. The transform lengths are $131072,131072,262144$. The mesh is too coarse to see every pair by endpoint signs. The verifier therefore also evaluates 14 rational points listed in `EXTRA`, each time checking the direct formula at the adjacent regular frequency against the Fourier transform. Only certified opposite signs produce a bracket. A poor choice of extra samples would leave too large a remainder. The choices supply no zero data to the proof.

## The horizontal comparison

Let $0<x\le1/2$ and $|t|\le4096$. A line zero at ordinate $\gamma$ contributes $x/(x^2+(t-\gamma)^2)>0$ to the horizontal logarithmic derivative. Every possible off-line pair lies more than $1/2$ away in ordinate. Its sum has numerator
$$
 2x\bigl(x^2+(t-\gamma)^2-v^2\bigr)>0
$$
over a positive denominator. Thus the actual completed reading increases strictly in modulus as one moves right at these heights. The [half-step test](../HalfStep.md) has ratio at most one there. The region where the actual logarithmic derivative has negative real part is empty in that part of the right half-strip. The finite truncations in the [recovery test](../MotionArea.md) have separate approximation errors.

Run `python -B quartic_w.py` from this directory. The [combined calculation](variation_w.py) repeats the count and uses its brackets directly. The next problem is to control what the roots above the checked region can do to a polynomial of arbitrary complexity.
