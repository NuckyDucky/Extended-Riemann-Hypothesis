# Taking the prime reading directly at cubes or fourth powers

In my [signed block result](SBP-Cubes.md) the block starts at a cube and each reading uses a square cutoff. Here I change the cutoff itself. There is no outer sum over a block.

Let $K$ be a number field of degree $d$, with $\Lambda_K(p)$ equal to $\log p$ times the number of primes of $K$ above $p$ with residue degree one. I include the residue degree one primes above ramified primes as well. For $X>0$ set

$$
w_X(p)=\max\left(0,\min\left(\frac1p-\frac1X,\frac2X-\frac1{2p}\right)\right),
\qquad
P_K(X)=\sum_{X/4<p\le X}\Lambda_K(p)w_X(p)-\frac{\log2}{2}.
$$

**Theorem.** Fix an integer $1\le q\le4$. If for every $0<\varepsilon\le1/2$ I have

$$
|P_K(j^q)|\le C_{K,q,\varepsilon}(j^q)^{-1/2+\varepsilon}
$$

for every sufficiently large integer $j$, then every zero of a Dedekind continuation in the open strip lies on the critical line. For the same $q$, a zero $\rho$ with $1/2+\varepsilon<\Re\rho<1$ forces arbitrarily large violating indices for every fixed nonnegative constant. I have not proved this upper estimate.

## Interpolate in $1/X$

Take integers $1\le A<B$ and $A\le X\le B$. Choose $s,t\ge0$ with $s+t=1$ and $s/A+t/B=1/X$. My [two-sided error bound](AbelPowerCutoffs.lean#L90-L138) is

$$
|P_K(X)-sP_K(A)-tP_K(B)|
\le6d\log B\left(\frac{B-A}{A}\right)^2.
$$

Indeed every weight is affine in the reciprocal cutoff except when crossing $p,2p,4p$. If none lies in $(A,B]$, the interpolation is exact. The [crossing count](AbelCubeMesh.lean#L101-L122) costs at most $3(B-A)$ because each of the three maps from primes to integers is injective. Each weight is $2$-Lipschitz in the reciprocal cutoff. Even a crossing therefore contributes an error at most $2(1/A-1/B)\le 2(B-A)/A^2$ before its prime coefficient, and $\Lambda_K(p)\le d\log B$. Multiplying gives the bound. I used no distribution theorem for primes in short intervals.

## How far apart can the cutoffs be?

Put $A=j^q$, $B=(j+1)^q$ with $j\ge1$. Then $B/A\le16$ and $(B-A)/A\le15/j$. Also $\sqrt X\le4j^2$ for $A\le X\le B$. Hence

$$
\sqrt X\left(\frac{B-A}{A}\right)^2\le900.
$$

For cubes the interpolation error is $O_K(X^{-2/3}\log X)$. For fourth powers it is $O_K(X^{-1/2}\log X)$. This logarithm is absorbed by every positive exponent. For example, once $\log X\le X^\varepsilon$, the [uniform estimate](AbelPowerCutoffs.lean#L140-L238) is

$$
|P_K(X)|\le\big(4C_{K,q,\varepsilon}+5400d(\log16+1)\big)X^{-1/2+\varepsilon}.
$$

I now apply the [field shell implication](AbelPrimeShell.lean#L54-L82). For $q>4$ this interpolation argument alone only gives the error order $X^{-2/q}\log X$.

## Comparison with my earlier fourth powers

[FourthGaps.lean](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/blob/fcb8fe0a5bb5a09d00a9979af4a7a9ed51f0bea0/verification/liu-cylinder/research/prime-lists/FourthGaps.lean#L10-L86) interpolates a positive hinge sum in $X$. Its convex chord controls positive excess when both endpoints pass a one-sided test. [FourthSamples.md](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/blob/fcb8fe0a5bb5a09d00a9979af4a7a9ed51f0bea0/verification/liu-cylinder/research/prime-lists/FourthSamples.md#L5-L29) considers a normalized split-prime prefix for the sextic of discriminant $-23$. It studies a convolved signed mean and [integrated chord errors](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/blob/fcb8fe0a5bb5a09d00a9979af4a7a9ed51f0bea0/verification/liu-cylinder/research/prime-lists/FourthSamples.md#L77-L105).

Here each compact weight turns at three thresholds and is zero outside its window. I bound the absolute error at each real cutoff by counting crossings. The argument applies to any number field. It allows a logarithm in the error and does not give the earlier constant-threshold estimate or identify its smoothed mean.

I checked [the general implication and both special cases](AbelPowerCutoffs.lean#L242-L311) in Lean 4.37.0 with [the existing independent dependencies](SBP-Audit.md). All seven printed axiom sets contain only `propext`, `Classical.choice` and `Quot.sound`.
