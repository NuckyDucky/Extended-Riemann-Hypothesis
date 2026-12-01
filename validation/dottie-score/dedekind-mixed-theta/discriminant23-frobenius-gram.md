# The Frobenius pairing of the three theta directions

Let $L$ be the splitting field of $f(X)=X^3-X-1$ over $\mathbb Q$, and let $F=\mathbb Q(\sqrt{-23})$. The three entries of the positive theta row, multiplied by $3$, are the derivatives $N_i=f'(\alpha_i)$ at the three roots of $f$. I use the order $(a,c,b)$ from the Fourier calculation. The $N_i$ have sum $3$, pairwise product sum $0$, and product $23$. Their polynomial is $g(T)=T^3-3T^2-23$. [Derivative labels and inverse](SexticThetaRoot.lean)

Baiying Liu pairs a direction at an embedding with a direction at its Frobenius partner in the proof of Proposition 8.4. Here is the calculation for the three-column block attached to $f$. Tim and Vladimir Dokchitser give the general Frobenius trace test and discuss this same sextic in their introduction. In their notation the diagonal calculation below takes $h(T)=T$ for $g$. [Liu, §8.5, Proposition 8.4](https://rh-polymath.zulipchat.com/user_uploads/99625/kmjO-xLDty5REw7N6-ZB4Bv3/Hexagon_2611.01371v3_GRH_Totally_Real_CM.pdf#page=32) · [Dokchitser and Dokchitser, pp. 1327–28, Theorem 1.1](https://msp.org/ant/2013/7-6/ant-v7-n6-p02-s.pdf#page=4)

## Which columns pair

Write $H_{ia}=N_{i+a}$, with indices modulo $3$. At a prime $p\ne 3,23$ splitting in $F$, Frobenius acts on the three labels by $i\mapsto i+t$. A completely split prime has $t=0$. A three-cycle has $t=1$ or $2$, according to the labeling at the chosen place. In the residue splitting field,

$$
B_e(a,b)=\sum_i H_{ia}^{p^e}H_{ib}
 =\begin{cases}9 & b=a+et\pmod3,\\0&\text{otherwise.}\end{cases}
$$

Indeed, a column paired with itself gives $\sum_i N_i^2=9$. Two different columns give the pairwise product sum $0$. The primes $101$ and $193$ are both $9$ modulo $23$. Modulo $101$ the cubic has roots $20,89,93$ and the $9$ stays on the diagonal. Modulo $193$ the cubic has no root, and the $9$ moves to another column and returns to the diagonal at depth three. The determinant is $9^3$ in either case. Quaternion painting keeps the labels ordered when the two Fourier phases are packed at the same Super Zeta input. Here the order tells which column to pair at the next step. [Pairing at every depth and its determinant](SexticFrobeniusGram.lean) · [Quaternion readout](WeightedThetaPaint.lean)

## A rational integer for each prime window

Put $T_n=\sum_i N_i^n$. Starting with $T_0=3,T_1=3,T_2=9$, the recurrence is $T_{n+3}=3T_{n+2}+23T_n$. The first diagonal pairing is $T_{p+1}$ modulo $p$. For every prime $p\ne3,23$ its residue is $9$ for three roots of $f$ modulo $p$, $0$ for no roots, and a third value for one root. If Frobenius fixes $a$ and swaps the two other derivative labels $b,c$, the residue is $a^2+2bc=3a(a-2)$. The two tests $0$ and $9$ can collide with this value only in characteristics $3$ or $23$. Using the $9$ test with the exception at $3$ gives the existing weighted complete-split mass at every cutoff. [Trace classifier and weighted mass identity](SexticTracePrime.lean)

The same sequence gives all coefficients of one logarithmic series at the origin. Expanding the logarithms and using the recurrence gives

$$
F(z)=-\sum_i N_i\log(1-N_i z)=\sum_{n\ge1}\frac{T_{n+1}}{n}z^n,\qquad
F'(z)=\frac{9+69z+69z^2}{1-3z-23z^3}.
$$

Let $D_M$ be the least common multiple of $1,\ldots,M$. Clear the denominators of the first $M$ coefficients and take the common divisor

$$
G_M=\gcd\left(D_M,\ \frac{D_M}{n}T_{n+1}\ (1\le n\le M)\right).
$$

For $M/2<p\le M$, the only denominator divisible by $p$ is $n=p$, and $D_M$ contains exactly one copy of $p$. It follows that each good three-cycle prime in that interval divides $G_M$ exactly once. No other good prime in the interval divides it. For instance, in $(100,200]$ the eight such primes occur in the exact factorization

$$
G_{200}=78\,(127\cdot131\cdot139\cdot151\cdot163\cdot179\cdot193\cdot197).
$$

The factor $78=2\cdot3\cdot13$ comes from below the window. [Common denominator lemma](PrimeWindowDenominator.lean) · [Sextic specialization](SexticTracePrime.lean)

## Error from the smaller primes

If $\sqrt M<p\le M/2$ divides $G_M$, both $n=p$ and $n=2p$ test their numerators modulo $p$. On a three-cycle, the second numerator $T_{2p+1}$ takes one of the values $ab^2+bc^2+ca^2$ and $ac^2+ba^2+cb^2$, where $a,b,c$ are the derivative labels. Their product is $5382=2\cdot3^2\cdot13\cdot23$. Thus every prime divisor in this middle interval is at most $23$. For $M\ge529$ the middle interval contains none. Each remaining prime at most $\sqrt M$ contributes at most $\log M$ to $\log G_M$, since $G_M$ divides $D_M$. Writing $\mathcal C_M$ for the primes in $(M/2,M]$ at which $f$ is irreducible gives

$$
0\le \log G_M-\sum_{p\in\mathcal C_M}\log p
\le\lfloor\sqrt M\rfloor\log M\qquad(M\ge529).
$$

This bounds the error in *reading* the dyadic prime sum from $G_M$. A bound on the deviation of the prime sum from its expected share still needs an estimate on $G_M$ itself. [Logarithmic error theorem](SexticTraceLogWindow.lean)

To see how the ordinary dyadic sum enters the two-cutoff weight, let $H(y)$ sum $\log p$ over three-cycle primes through $y$. Start at $M=\lfloor y\rfloor$. Replace each dyadic shell by $\log G_M$ and replace $M$ by $\lfloor M/2\rfloor$, stopping below $529$. Add the exact $H(M)$ at that last cutoff and call the result $\widehat H(y)$. For $y\ge529$, summing the proved errors over the disjoint shells gives

$$
0\le\widehat H(y)-H(y)\le
\frac{\sqrt y\log y}{1-2^{-1/2}}.
$$

The project's weighted three-cycle mass is $B(x)=x\int_x^{2x}H(y)y^{-2}\,dy$. A prime $p\le x$ gets weight $1/2$, a prime $x<p\le2x$ gets $x/p-1/2$, and larger primes get zero. Replacing $H$ by $\widehat H$ in this positive integral gives an upper estimate with error $O(\sqrt x\log x)$. The arithmetic question is whether this explicit average is at most two-thirds of the weighted quadratic split-prime mass, up to $C_\varepsilon x^{1/2+\varepsilon}$ on arbitrarily late full windows. These integral and dyadic summation consequences follow on paper from the displayed bounds. [Weight definition](TwoCutoffRamp.lean) · [Weighted criterion](SexticThetaWindow.lean)

## Question about the determinant comparison

Can a choice of weighted theta derivatives retain this diagonal divisibility at the three-cycle primes in one global determinant? The local choice has a constraint visible by depth three, when the paired column returns to itself. Liu estimates derivatives of sections of the form (19), with the Frobenius partners and weights prescribed in (21). An application to this sextic would need such a family together with an Archimedean estimate for the same columns. [Liu, §8.5, equations (19)–(23)](https://rh-polymath.zulipchat.com/user_uploads/99625/kmjO-xLDty5REw7N6-ZB4Bv3/Hexagon_2611.01371v3_GRH_Totally_Real_CM.pdf#page=31)

## Reproducibility

In the pinned field environment, run the following with the Lean binary directory and compiled import directories used for the theta-root replay. The runner checks the existing four modules and the four modules for this calculation. The formula for $F'(z)$ and the numerical factorization example above follow by the displayed arithmetic. The Lean replay covers the universal prime tests, common divisor and logarithmic error. [Runner](replay-discriminant23-prime-areas.ps1) · [Replay and source hashes](discriminant23-frobenius-gram-replay.txt)

~~~powershell
./replay-discriminant23-prime-areas.ps1 -ThetaFrobenius -LeanBin $LeanBin -ImportPaths $ImportPaths -OutputFolder ./theta-frobenius-replay
~~~
