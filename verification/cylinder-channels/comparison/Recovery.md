# Recovering the real root from the rest of the spectrum

I started with the fold of two reciprocal exponential maps. Its real parameter $d$ satisfies $\cos d=d$ and $0<d<1$. Now I can leave that root out of the measurements and ask whether the rest of the construction determines it.

## Choose the data you have

| Available data | Operation | Output |
|---|---|---|
| Nonreal levels $N+1$ through $2N$ for $N\ge1$ | Divide by its actual harmonic weight | A strict lower estimate for $1/\pi$ with an explicit error |
| First $N$ nonreal levels and $\pi$ | Multiply a ratio of squared radii | An enclosure of $d$ for $N\ge4$ |
| First $2N$ levels in one unknown real unit | Use the second block to calibrate the first | A scale-invariant estimate and a finite enclosure |
| An exact moment and the first $N$ pairs | Subtract their signed contribution | An enclosure with a power tail |
| Only the determinant coefficients | Run the integer recurrence | A certified decimal interval without a root table |
| All individual nonreal squares, shuffled and scaled by one unknown complex number | Take two reciprocal sums | The missing $d$ and the multiplier, with convergence in every complete enumeration |

Run the commands below from this directory with Python 3.11 or newer. The scripts use the standard library. [The Lean sources](source/) prove the mathematical identities and bounds. The table distinguishes an enclosure with a finite error bound from an estimate that converges without a supplied rate.

## The two reference grids

Let $u_k=x_k+i t_k$ be the first-quadrant representative at level $k\ge1$ for $\cos^2 u=u^2$. This includes both signs of $\cos u=\pm u$. The squared spectrum has one real entry $d^2$ and the two entries $u_k^2,\overline{u_k^2}$ at each level. Level $k$ has index $k-1$ in Lean. It satisfies $x_k+\arcsin(t_k/\sinh t_k)=\pi k$. The [level argument](source/OddLevels.lean) fixes the enumeration.

The [original calculation](Applications.md#read-the-pole-directly-from-the-roots) compares each pair with two copies of the square of $\pi(k-1/2)$. Change the reference to $(\pi k)^2$ and keep the same principal complex powers. Write

$$
I(s)=(d^2)^{-s}+\sum_{k\ge1}\left[(u_k^2)^{-s}+(\overline{u_k^2})^{-s}-2((\pi k)^2)^{-s}\right].
$$

The [paired series](source/OddIntegerSeries.lean) converges absolutely and locally uniformly for $\Re s>-1/2$. At the real endpoint $-1/2$ its [partial sums diverge to minus infinity](source/OddGridBoundary.lean). This assertion concerns the series representation. The [continuation](source/OddGridReference.lean) is entire.

Writing $J$ for the original correction, [comparison with the reference series](source/OddGridEquality.lean) gives, for $\Re s>-1/2$ and $2s\ne1$,

$$
I(s)-J(s)=2\pi^{-2s}(2^{2s}-2)\zeta(2s),\qquad
I(1/2)-J(1/2)=4\log 2/\pi.
$$

On $0<\Re s<1/2$ the prefactor is nonzero. Thus the two convergent sums agree exactly at zeros of $\zeta(2s)$, with the [same vanishing order](source/OddTwoGrids.lean). Already at a finite cutoff the real term and all nonreal terms cancel in the difference. This tells me what the equality measures. Locating the points of equality requires further information.

## A better finite measurement at one half

Put $b_k=2x_k/(x_k^2+t_k^2)$, $H_N=\sum_{k=1}^N1/k$ and

$$
B_N=\sum_{k=N+1}^{2N}b_k,\qquad w_N=2(H_{2N}-H_N),\qquad q_N=B_N/w_N.
$$

Using the exact mass of the reference band removes the discrepancy between $w_N$ and $2\log 2$. The [sign and bound](source/OddIntegerBand.lean) hold for every positive $N$.

$$
0<1/\pi-q_N\le\frac{3\log^2(42N)}{4\pi^3 N^2 w_N}.
$$

For the finite part, put $L=\log(21N)$ and $A_N=d^{-1}+\sum_{k=1}^N b_k-2H_N/\pi-4\log 2/\pi$. The [corrected prefix](source/OddIntegerTail.lean) satisfies

$$
0<A_N-J(1/2)\le\frac{L^2+L+4}{\pi^3N^2}.
$$

~~~sh
python3 -B integer_example.py 32768
~~~

This uses 65,536 levels. The [integer band example](integer_example.py) encloses the ratio of the old absolute error to the new one between $1498.934$ and $1500.050$. It places $J(1/2)$ in $[0.289987736175,0.289987742166]$. The factor of roughly 1,500 is specific to this experiment.

## A product with the real root removed

The value and derivative at the origin give $I(0)=1$ and $I'(0)=0$. [Differentiating](source/OddDottieProduct.lean) brings down one logarithm from the real term and a pair of conjugate logarithms from each nonreal level.

$$
0=-2\log d+2\sum_{k\ge1}\log\frac{(\pi k)^2}{x_k^2+t_k^2},
\qquad
d=\prod_{k\ge1}\frac{(\pi k)^2}{x_k^2+t_k^2}.
$$

Write $P_N$ for the product through level $N$. The [tail theorem](source/OddDottieTail.lean) gives $0\le\log(P_N/d)\le (L^2+2L+2)/(\pi^2 N)$ for $N\ge4$. The [product example](dottie_product.py) with $N=4096$ returns $0.738158802213\le d\le0.740972961045$.

### Let the roots supply the unit

I can replace $\pi$ by $1/q_N$ in each factor. The [new product](source/OddRootOnly.lean) uses the first block for the radii and the next block for $q_N$.

$$
S_N=\prod_{k=1}^N\frac{k^2}{q_N^2(x_k^2+t_k^2)},\qquad
E_N=\frac{L^2+2L+2}{9N}+\frac{\log^2(42N)}{18N B_N}.
$$

With the canonical coordinates, $S_N e^{-E_N}\le d\le S_N$ for $N\ge4$ and [both endpoints converge to $d$](source/OddRootRecovery.lean). Multiplying every coordinate by any real $c\ne0$ replaces $q_N$ by $q_N/c$ and every squared radius by $c^2$ times itself. Each factor in $S_N$ is unchanged at that very cutoff. For unknown scale, use the canonical lower bound $1/8$ in place of $B_N$ in $E_N$. [The scale-free proof](source/OddScaleFree.lean) verifies the resulting enclosure.

~~~sh
python3 -B dottie_product.py 4096
python3 -B root_only.py 32768
python3 -B root_only.py 2048 --scale 1000
~~~

At $N=32768$ the unscaled [two-block calculation](root_only.py) gives $0.738690395215\le d\le0.739783519151$. The example generator uses $\pi$ to construct root boxes and accepts positive integer rescalings. The estimator sees just the boxes, their level order and the block length. Rounding the boxes can change the printed endpoints. A common real scaling leaves the exact product unchanged.

## A second route through integer moments

Start with $D(v)=\cos^2(\sqrt v)-v=\sum_{j\ge0}a_jv^j$. Here $a_0=1$ and $a_j=(-4)^j/(2(2j)!)-\mathbf1_{j=1}$ for $j\ge1$. I use $p_m$ here for the full inverse moment, distinct from the one-pair reading in the [pole example](Applications.md).

$$
p_m=d^{-2m}+\sum_{k\ge1}2\Re(u_k^{-2m})
=-m a_m-\sum_{i=1}^{m-1}a_i p_{m-i},\qquad m\ge1.
$$

The important step is [identifying the coefficients with the actual roots](source/OddNewtonConvolution.lean). The [resolvent](source/OddResolvent.lean) and [Taylor expansion](source/OddTaylorTrace.lean) evaluate the [logarithmic derivative](source/OddLogDerivative.lean) near zero. Comparing coefficients in $-vD'=D\sum_{m\ge1}p_mv^m$ gives the recurrence. The first four moments are $2,10/3,92/15,3538/315$. Substitution of the product for $d$ gives an [identity between the two calculations](source/OddClosure.lean) at every positive integer.

If I have $N$ pairs, subtract their contribution from $p_m$. The error in the resulting estimate of $d^{-2m}$ is [at most](source/OddMomentTail.lean) $2/((2m-1)N^{2m-1})$. If the lower endpoint is strictly positive, invert the endpoints in reverse order and take the $2m$-th roots. If it is zero or negative, increase $N$ until the lower bound is positive.

~~~sh
python3 -B moment_example.py 12 32
~~~

[This calculation](moment_example.py) returns a width of $10^{-39}$ for $d$. The signed contributions are enclosed before summation. The [tail and recovery proof](source/OddMomentRecovery.lean) and the software's interval arithmetic play different roles.

### Without a root table

Omit the entire nonreal spectrum and use $|u_k|\ge3k/2$. The [error bound and ratio limit](source/OddTraceRatio.lean) give

$$
|p_m-d^{-2m}|\le e_m=4(4/9)^m,\qquad
\lim_{m\to\infty}\sqrt{p_m/p_{m+1}}=d.
$$

For an enclosure check $l^{2m}(p_m+e_m)<1<h^{2m}(p_m-e_m)$ with $0\le l<h$. This proves $l<d<h$. I scale the recurrence by the factorial, putting $T_m=(2m)!p_m$ and $A_j=(2j)!a_j$ for $j\ge1$. Then

$$
T_m=-m A_m-\sum_{i=1}^{m-1}\binom{2m}{2i}A_i T_{m-i}.
$$

It uses integers only. [Integrality](source/OddIntegralTrace.lean) and the [executable recurrence](source/OddIntegerAlgorithm.lean) justify the calculation. At $m=180$ the [813-digit integer](source/OddTrace180.lean) and [cleared endpoint comparisons](source/OddTraceExact.lean) are evaluated with `decide +kernel`. The [cosine proof](source/OddDottieCheck.lean) checks the same endpoints independently by bounding the alternating series. Both proofs imply the same [exact floor of $10^{110}d$](source/OddFirstDigits.lean).

~~~sh
python3 -B trace_example.py 180
~~~

The [integer script](trace_example.py) computes the endpoints from the recurrence. It never asks for $\pi$, a root list, a prior decimal for $d$, or a cosine evaluation. The endpoint denominator is $10^{120}$. The interval width is $35{,}697{,}404/10^{120}$. Its endpoints share 110 decimal places.

## Remove the labels and the complex scale

Drop $d^2$ and take **both individual squares** at every nonreal level, exactly once each. Multiply every square by the same unknown $c\in\mathbb C\setminus\{0\}$, then enumerate the results in any order as $w_j$. The decoder needs only

$$
A=\sum_j w_j^{-1},\qquad B=\sum_j w_j^{-2},\qquad R=\Re(B/A^2).
$$

Let $a=2-d^{-2}$. The first two moments give $A=a/c$ and $B=(10/3-d^{-4})/c^2$. Thus the ratio cancels the multiplier. The remaining equation is $(a^{-1}-3)^2=3(5-R)/2$. The [easy coarse bounds](source/OddShape.lean) $1/2<d^2<3/5$ put $a$ in $(0,1/3)$ and fix the sign of the square root. I recover both unknowns by

$$
a=\frac{1}{3+\sqrt{3(5-R)/2}},\qquad d=\frac{1}{\sqrt{2-a}},\qquad c=\frac{a}{A}.
$$

The [unordered identity](source/OddUnordered.lean) uses summability of the individual terms. The [prefix theorem](source/OddShuffledLimit.lean) proves convergence to both answers and uniqueness of the common multiplier. A prefix can stop between the two entries of a level. The theorem supplies no uniform rate over permutations.

~~~sh
python3 -B shuffled_example.py 2048 --scale=2+3j --seed 73
python3 -B shuffled_example.py 2048 --scale=2+3j --seed 73 --omit 1
python3 -B test_recovery.py
~~~

In the first [floating-point example](shuffled_example.py), the estimates are $0.739084034423157$ and $2.00110477493+3.00165716239i$. Omit the first pair and the root estimate moves to $0.740096274659868$, even though the imaginary part of the ratio remains within $10^{-15}$ of zero. This is a useful failure test. A small imaginary residual alone cannot establish that the list is complete.

The [regression tests](test_recovery.py) compare independent power series calculations, both Lean endpoint literals and the floor, check interval overlap after changing units, and exercise missing data. See the [replay records](README.md#recovering-the-real-root) for the corresponding kernel evidence.
