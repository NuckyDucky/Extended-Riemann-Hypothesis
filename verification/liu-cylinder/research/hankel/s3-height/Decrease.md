# A strict decrease through $2^{66}$ for the cubic splitting field

*Nick Scott · 19 December 2026*

Let $W$ be the splitting field of $X^3-X-1$. I use the exact [dyadic reading](../PairGap.md) $G_n$ of the prime powers of norm at most $2^n$. Here I obtain
$$
  G_{n+1}<G_n\qquad(0\le n\le 2^{66}).
  \tag{1}
$$
This controls the **direction** of every step in this range. The bound $|G_n|<1$ through $2^{79}$ permits either direction. The two results use the same zero count. Neither establishes recurring decreases arbitrarily far out.

This is a written proof with a [reproducible interval and integer calculation](decrease_w.py). Lean checks the general pair criterion separately. The interval computation and the argument below are outside that formalization.

## 1. Separate the three contributions

Write $g_n=G_n^\infty$ for the full reading. For each positive ordinate use
$$
 v=\rho-1/2,\qquad \lambda=(9/4-v^2)^{-1},\qquad
 w=\lambda(1-9\lambda/4)(1-2\lambda)^2,\qquad
 z=\pm\tfrac18\sqrt{1-9\lambda/4}.
$$
The corresponding two roots have equal masses. In the original all-zero sum each sign has mass $w/4$. A critical-line pair of ordinates $\pm\gamma$ therefore gives mass $w/2$ per sign with multiplicity. The sum uses ordered pairs. Include both signs at every positive and negative ordinate. In particular retain both positive ordinates in an off-line quartet with their conjugates, counting multiplicity. With $d=z-z'=x+iy$, the full decrement is
$$
 g_n-g_{n+1}=\sum_{z,z'}\Re\big(m_z m_{z'}d^2(1-d^2)^n\big).
 \tag{2}
$$
There are three quantities to compare. Pairs of counted low zeros contribute positively or zero. Pairs containing an uncounted high zero can contribute negatively. Finally there is the error at **both** prime cutoffs.

Put $H=4096$. The [quartic proof](Quartic.md) accounts for all zeros with $|\Im\rho|\le H$. These low atoms lie on the real axis. Their mass is $L\le13/25$. The [high mass estimate](Variation.md#the-tail-mass-in-1) and the bounds in [Section 3 of the pair calculation](../PairGap.md) give
$$
 U=\sum_{\rm high}|m_z|\le1/400,\qquad
 |\Im z|\le h=1/(7H^3),\qquad
 |z|<1/8 .
$$
Here $h$ bounds the height of each high atom. The difference has $|y|\le2h$. For a high atom,
$$
 |\arg m_z|\le1/3000.
$$
Indeed $|\arg\lambda|\le1/|\gamma|$ since the real part of its denominator is at least $\gamma^2$ and the imaginary part at most $|\gamma|$ in magnitude. Also $|\Im\lambda|\le|\gamma|^{-3}$, $|\lambda|\le|\gamma|^{-2}$. Each remaining linear factor has real part at least $1-9/(4H^2)$ and argument of magnitude at most $3/H^3$. The low masses have zero phase.

## 2. Bound the losses without a high-zero hypothesis

For $n\le 2^{66}$ we have $ny^2\le4nh^2\le1/784$. If $nx^2\le64$, set $\theta=\arg(m_zm_{z'})+n\arg(1-d^2)$ with the small arguments chosen separately. For a zero mass the bound is automatic. Otherwise
$$
 |\theta|\le1/1500+(32/15)n|xy|
 \le1/1500+(32/15)\cdot8/28.
$$
This uses $\Re(1-d^2)\ge15/16$. Thus $c=\cos\theta\ge1-\theta^2/2>0.81$. Completing the square gives
$$
 \Re(e^{i\theta}d^2)
 =c(x-y\tan\theta)^2-y^2/c.
$$
The [kernel identity](../PairGapGeometry.lean) gives $|1-d^2|^n\le e^{ny^2}\le784/783$. These two estimates bound each summand of (2) below by
$$
 -\tfrac54\,|m_zm_{z'}|y^2 .
 \tag{3}
$$

If $nx^2>64$, the same kernel identity and $1-t\le e^{-t}$ give
$$
 |1-d^2|^n \le
 \exp\left(ny^2-nx^2\frac{1-y^2-x^2/2}{(1+y^2)^2}\right)
 \le e^{1/784-19\cdot64/20}<e^{-60}.
$$
Here $|x|\le1/4$. Even $(1/16+4h^2)e^{-60}<7\cdot10^{-28}$ follows from the first eleven terms of $e^3>20$. Thus the total loss for this case, among pairs containing a high atom, is below
$$
 D_{\rm far}=7\cdot10^{-28}(2LU+U^2).
$$
Using (3) for all remaining pairs containing a high atom bounds the loss by
$$
 D_{\rm far}+\tfrac54(2LU+4U^2)h^2 <2\cdot10^{-26}.
 \tag{4}
$$

For $n\ge 2^{58}$ I can use much less of the low mass. Take a low ordinate $\gamma\le H/2$ and a high ordinate. The real parts of their lifts differ by at least
$$
 \frac1{16}\left(\frac9{H^2+9}-\frac9{4H^2}\right).
$$
Indeed, on the positive branch, the low lift is at most $\sqrt{1-9/(H^2+9)}/8$ and the real part of the high lift is at least $\sqrt{1-9/(4H^2)}/8$. The lower bound follows by subtracting these and bounding the sum of the two square roots by two. The gap forces $nx^2>64$. Opposite branches also force $nx^2>64$ since each counted positive lift is at least $11/100$ and the high lifts satisfy the preceding lower bound.

The total low mass from $H/2$ upward is $L_*\le18/10000$ by the integer calculation in Section 3. For same-branch mixed pairs, either order, the sum of absolute products times $y^2$ is therefore at most $L_*Uh^2$. For the high–high term, on **each branch** the absolute mass is $U/2$. Over all pairs in that branch,
$$
 \sum |m_z m_{z'}|(\Im z-\Im z')^2
 =2\Big(\sum |m_z|\Big)\Big(\sum|m_z|(\Im z)^2\Big)
    -2\Big(\sum|m_z|\Im z\Big)^2
 \le 2(U/2)^2h^2.
$$
Including extra same-branch pairs in this nonnegative upper sum is harmless. Adding both branches and (3) gives the stronger loss bound
$$
 D_{\rm far}+\tfrac54(L_*U+U^2)h^2 <6.1\cdot10^{-29}.
 \tag{5}
$$

## 3. Integer lower bounds for the low pairs

The [count](quartic_w.py) supplies rational brackets $[l/D,r/D]$ for the positive ordinates, $D=768$. The verifier requires every bracket to start above zero and rejects any that straddle $H$. Keep the 27,566 occurrences with $0<l<r\le HD$ and take multiplicity $m=1,1,2$ for the three factors respectively. Set $a=4l^2+9D^2$, $b=4r^2+9D^2$. Each bracket gives a positive and a negative lift, bounded by the endpoint values of
$$
 t\longmapsto \frac{t}{4\sqrt{4t^2+9D^2}}
$$
and their negatives. For either sign the mass is at least
$$
 \frac{m(4D^2)(4l^2)(a-8D^2)^2}{2b a^3}.
$$
This uses the right endpoint for $\lambda$ and the left for both increasing factors in $w$. For the mass of both signs combined use the upper bound $4mD^2/a$. Include every bracket whose right endpoint reaches $H/2$ in the upper bound for $L_*$. Integer division and square root at scale $P=10^{26}$ round lower values down and upper values up.

The calculation verifies $L>51/100$, $L_*<18/10000$, and $|z|\ge11/100$ for the low atoms. For the first steps opposite signs alone give the lower bound
$$
 A_n=\tfrac12(51/100)^2(11/50)^2(15/16)^n.
 \tag{6}
$$

For a longer range fix $N=2^k$, $12\le k\le66$. A pair with
$a_0<Nx^2\le b_0$ contributes to every step $n\le N$ at least its lower mass product times
$$
 \frac{a_0}{N}\left(1-\frac{b_0}{4096}\right)^{4096}.
 \tag{7}
$$
Indeed doubling $N$ increases $(1-b_0/N)^N$, by squaring the half step. At $15\le k\le58$ the single band $(1/2,3/2]$ suffices with power factor rounded down to $1/5$. At the remaining exponents use consecutive cut points
$$
 (1,2,4,6,8,12,16,24,32,48,64,80,96,128,160,192,256)/32.
$$
The code sorts the signed intervals by lower endpoint. For each possible left interval it finds a consecutive list of right intervals. It tests the *smallest* possible separation against the lower band edge and the *largest* possible separation against the upper edge. Prefix maxima of right endpoints can discard some candidates. No discarded candidate is needed. A prefix sum of lower masses gives the bound for the list in one subtraction. Both orders enter, with no overlap across bands.

The certified lower bounds for the nonnegative part from low pairs are

| Range | Lower bound |
| --- | ---: |
| $n\le4096$ | $10^{-6}$ |
| $4096<n\le2^{58}$ | $4\cdot10^{-26}$ |
| $2^{58}<n\le2^{66}$ | $6.4\cdot10^{-29}$ |

For each $n>4096$ use the first power of two at least $n$. The smallest rounded certificate in the last row is $6841\cdot10^{-32}$ at $k=66$.

## 4. Pay for both dyadic cutoffs

For $n\ge100$, the [dyadic tail bound](../PairGap.md) gives
$$
 |G_n-g_n|\le (2\cdot209/400+1/250)\cdot
 4(7n/6+25/9)2^{-3n/5}(77/64)^n .
$$
Its right side decreases. The sum of two consecutive errors is below $10^{-7}$ from 100 and below $10^{-300}$ from 4096. Thus (4), (5) and the table prove (1) from 100.

For $24\le n\le100$ I use a sharper calculation. Let $\psi(x)=\sum_{m\le x}\Lambda(m)$ for the ordinary von Mangoldt function. For integral $s\ge2$,
$$
 \psi(s)-\psi(\lceil s/2\rceil)
 \le \log\binom{s}{\lfloor s/2\rfloor}\le s\log2.
$$
Each prime power above the half cutoff through $s$ contributes one to its prime's valuation of this binomial coefficient by the factorial valuation formula. Induction using $\lceil s/2\rceil\le 2s/3$ gives $\psi(x)\le3x$. The corresponding ideal-power mass in $W$ is at most $6\psi(x)\le18x$ by the local degree formula.

Write $Y=2^n$, $T=\log Y$. For each integer $i\ge0$ partial summation gives
$$
 \sum_{N\mathfrak q^k>Y}\frac{\log N\mathfrak q}{(N\mathfrak q^k)^2}
       \frac{(\log(N\mathfrak q^k)-T)^i}{i!}
 \le \frac{36}{Y}.
 \tag{8}
$$
Use the cumulative mass on $(Y,x]$. The negative derivative of $x^{-2}(\log(x/Y))^i/i!$ is bounded above by $2x^{-3}(\log(x/Y))^i/i!$, and the upper endpoint term vanishes. The integral after $v=\log(x/Y)$ uses $\int_0^\infty e^{-v}v^i\,dv=i!$.

For the prime coefficient at $t=T+v$ put $u=(3-\sqrt{9-4z})/2$. Expand
$$
 \frac{e^{(T+v)u}}{3-2u}=
 \sum_{i\ge0}\frac{v^i}{i!}\frac{e^{Tu}u^i}{3-2u}.
$$
For each column $i$ apply the four-term stencil and the signed binomial transformation for $b_j$ in [equation (1)](../PairGap.md) to $e^{Tu}u^i/(3-2u)$ before multiplying by $v^i/i!$, obtaining $d_{ij}$. Only $i\le n+3$ can contribute since $u(0)=0$. By (8) the error in $b_j$ is at most $r_j=36Y^{-1}\sum_i |d_{ij}|$. Keep the signs until that absolute value. With $B_j=(209/400)64^{-j}$ bounding the full $|b_j|$, the cost is
$$
 F_n=\sum_{j=0}^n\binom nj\sum_{i=0}^j\binom{2j}{2i}
         (2B_{j-i}+r_{j-i})r_i .
$$
Here the symmetry of the inner binomial coefficients combines the two mixed terms. Arb verifies $F_n+F_{n+1}+10^{-25}<A_n$ for each $24\le n<100$. At $24,25$ the respective upper bounds are $0.000481,0.000314$. Together with (4) and (6) this proves (1) there.

Finally [direct evaluation](dyadic_gap.py) checks each decrease at $0\le n<24$ by summing the prime powers of norm at most $2^{24}$. The endpoint belongs to each cutoff.

## Reproduce the calculation

Run from this directory with Python 3.12 and `python-flint==0.9.0`.

```sh
python -B decrease_w.py
```

The script recomputes the small stages, the count and the mass bound. It checks the phase constants as rational numbers, the low pairs with integers and the shifted prime kernels with interval arithmetic. No list of ordinates is read from a previous run.

## What is left

The step where $n$ meets the verified height is explicit. To use the same small-phase argument at higher stages one needs a bound on $n\,|\Im z-\Im z'|^2$. The available height gives $4n/(49H^6)$. Fixing $H$ and increasing $n$ eventually loses that control. To settle the field condition by the two-reading criterion we need a mechanism that works at arbitrarily late steps. The size of this finite range alone says nothing about that quantifier.
