# Where the triangle changes sign

*Research note · Nick Scott · 19 December 2026*

Start the [full-turn triangle](TurnDifference.md) at $59$. Counting split primes puts the middle vertex above the chord. Weighting each prime by $\log p$ puts the same vertex below it. At what exponent of $\log p$ does it cross?

Let $W$ be the splitting field of $X^3-X-1$. In this note a split prime means a prime for which the cubic has three distinct roots. Put

$$
A_n=\{p\text{ split}:n<p\le8n\},\qquad
B_n=\{p\text{ split}:8n<p\le64n\}.
$$

For integer $n\ge1$ put $\ell=\log(8n)$ and

$$
F_n(s)=8\sum_{p\in A_n}\left(\frac{\log p}{\ell}\right)^s
 -\sum_{p\in B_n}\left(\frac{\log p}{\ell}\right)^s .
$$

The normalizing factor $\ell^{-s}$ preserves the sign. The exponent $0$ counts primes. At $1$ we get $F_n(1)=8G_1(n)/\ell$. Here $G_1(n)$ is the log weight of $A_n$ minus one eighth of the log weight of $B_n$.

**Finite statement.** If both sets are nonempty, there is a unique real number $s_n$ with $F_n(s_n)=0$. Its middle vertex lies above the chord for $s<s_n$ and below it for $s>s_n$. In fact $8n$ is composite, so every base in the first sum lies strictly between zero and one and every base in the second exceeds one. The normalized difference decreases continuously from $+\infty$ to $-\infty$. The sign rule for the original weights follows by undoing the positive normalization. [Lean](TurnWeightBalance.lean) proves this for any two nonempty finite sets separated by a pivot as in `log_turns`. If just one side is empty, the sign is fixed. With both empty every exponent gives zero.

| Start | First count | Second count | Count gap | Log gap | Balance $s_n$ |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 59 | 11 | 72 | +2 | −7.060398 | 0.6458562 |
| 472 | 72 | 449 | +15.875 | +4.589589 | 1.0354135 |
| 3,776 | 449 | 2,994 | +74.75 | −58.097989 | 0.9313139 |
| 30,208 | 2,994 | 20,503 | +431.125 | −313.187669 | 0.9456072 |

Both gap columns divide the second stretch by eight. The displayed balance points are numerical. The [integer check](../prime-lists/turn_balance.py) certifies the log signs at every start from 1 through 30,208. It encloses the logarithms using 20 terms of the series for $2\operatorname{arctanh}$ after reducing the argument to $[0,1/3]$. There are 24,786 strict changes between count and log weight, all in the same direction. The counts tie at 25, 72 and 73. Seven starts have one side empty.

## How far the crossing lies from one

The rest is a written calculation. The unconditional [fixed-field Chebotarev estimate recalled by Thorner and Zaman, equation (1.2)](https://arxiv.org/pdf/1803.02823#page=1) implies, for every fixed $a>0$,

$$
\vartheta(x)=\sum_{p\le x,\ p\text{ split}}\log p
       =x/6+O_{W,a}(x/(\log x)^a).
$$

This uses partial summation. Any exceptional real zero for this fixed field has fixed real part less than one, so its contribution also satisfies this estimate. In particular both sets are eventually nonempty.

On the two intervals put $v=p/n$, $u=\log(v/8)$. Uniformly for $0\le s\le2$,

$$
\frac{d}{ds}(1+u/\ell)^s=\frac{u}{\ell}+O(\ell^{-2}).
$$

The split prime counting formula on either fixed interval $a<v\le b$, by partial summation against the smooth function $\log(v/8)$, yields

$$
\sum_{\substack{an<p\le bn\\p\text{ split}}}\log\frac{p}{8n}
=\frac{n}{6\ell}\int_a^b\log(v/8)\,dv+O(n/\ell^2).
$$

The first integral times eight minus the second is $-56\log8$ by dilation. Hence

$$
F'_n(s)=-\frac{56\log8}{6}\frac{n}{\ell^2}\big(1+O(\ell^{-1})\big).
$$

Since $F_n(1)=o(n/\ell^2)$, there is a crossing in $(0,2)$ for every sufficiently large $n$. Applying the mean value theorem between $1$ and $s_n$ gives

$$
\boxed{\displaystyle s_n-1=\frac{6}{7\log8}\frac{\ell}{n}
 G_1(n)\big(1+O(\ell^{-1})\big).}
$$

In particular $s_n\to1$. The fixed-field estimate even gives $s_n-1=O_{W,a}((\log n)^{-a})$ for every fixed $a>0$. A bound by a fixed negative power of $n$ would be stronger. The displayed formula transfers such a bound, with the indicated logarithm, directly to $G_1$.
