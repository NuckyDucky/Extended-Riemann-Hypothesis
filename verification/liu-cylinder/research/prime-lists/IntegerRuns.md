# A product of split primes between two consecutive powers

*Research note · 19 December 2026 · Nick Scott*

For Liu's cubic I can phrase the open estimate as a comparison of natural numbers. I can also specify how many consecutive failures would be forced by a zero off the line.

Let $W$ be the splitting field of $x^3-x-1$. Write $\mathcal P$ for the primes where the polynomial has three distinct roots. At a positive integer $n$ set

$$
X=16n^2,\qquad Z_n=\prod_{\substack{p<X\\p\in\mathcal P}} p^{X-p}.
$$

Call $n$ a pass if

$$
\boxed{\qquad n^{64n^5} Z_n^3 < (n+1)^{64n^5}.\qquad} \tag{1}
$$

The three conditions below are equivalent for the admissible parameters in [Liu, Theorem 12.2](https://arxiv.org/pdf/2612.28560#page=42).

1. $C(T)=o(T)$.
2. Every positive integer passes (1).
3. For some fixed $0<\varepsilon<1$ and arbitrarily large integers $M$, **every** block of $\lceil M^{1-\varepsilon}\rceil$ consecutive integers contained in
   $$
   [M,\lfloor M(\log M)^2\rfloor]
   $$
   contains at least one pass.

There are two additional conclusions.

* **Unconditionally**, for each fixed $0<\varepsilon<1$, every sufficiently late interval of this form contains at least $\lceil M^{1-\varepsilon}\rceil$ **consecutive passes**.
* If the critical-line statement for $W$ fails, every sufficiently late interval of this form also contains at least $\lceil M^{1-\varepsilon}\rceil$ **consecutive failures**. Both statements then hold on the same intervals.

The first conclusion supplies an arithmetic success in every late interval. Condition 3 asks for a pass in each much smaller block. I have not proved that condition.

## Two views of the same product

I can find the primes by testing $t^p=t$ in $\mathbb F_p[t]/(t^3-t-1)$. This means the cubic divides the product of all distinct monic linear factors over $\mathbb F_p$.

I can instead use the principal form of discriminant $-23$. By [Serre, Section 2.1.2, PDF page 16](https://www.college-de-france.fr/media/jean-pierre-serre/UPL9140953003901187132_14___Lectures_on_N_X.pdf#page=16), away from 23 the split primes are represented by $x^2+xy+6y^2$. Completing the square gives

$$
4p=a^2+23b^2,\qquad a,b>0,\quad a\equiv b\bmod 2.
$$

Indeed $a=|2x+y|, b=|y|$. A representation implies $(\frac p{23})=1$ for $p\ne23$. The axes give either a square or the ramified prime and its square multiples. The restriction to positive coordinates leaves one representation of each split prime. A norm-$p$ element generates one of the two conjugate prime ideals. Each ideal has just the two generators related by multiplication by $-1$, and conjugation supplies the other sign choice.

The ellipse $a^2+23b^2<64n^2$ contains the points used for (1). Each point contributes the prime with integer exponent $(64n^2-a^2-23b^2)/4$. On the cylinder the same exponent is the distance from the prime to the cutoff in the ordinary $X$ coordinate. Its contribution to the logarithm includes the additional factor $\log p$.

## Why consecutive powers appear

With $A(X)=\sum_{p\in\mathcal P}(X-p)_+\log p$ put

$$
D(u)=e^{-3u/2}A(e^u)-e^{u/2}/12 .
$$

Since $\log Z_n=A(16n^2)$, (1) is exactly

$$
D(\log(16n^2))<b_n,\qquad
b_n=\frac{n^2}{3}\log(1+1/n)-\frac n3 .
$$

For $t>0$, $t-t^2/2\le\log(1+t)<t$, so $-1/6\le b_n<0$. In fact $b_n=-1/6+O(1/n)$. This is the reason for choosing 16. The scale of the first correction agrees with the threshold on the [original triangle](Triangle.md). That argument gives $D(\log X)<-1/6$ for every $X>4$ when condition 1 holds. This proves $1\Rightarrow2$, and $2\Rightarrow3$ is immediate. See [the Lean comparison](IntegerProduct.lean) for the two one-sided implications at a given $n$.

## A long interval of one sign

Let $\alpha=\sup_\lambda(\Re\lambda-1/2)$ over nontrivial zeros of $\zeta_W$. Suppose $\alpha>0$. The [short-window theorem](ShortWindows.md) supplies large positive and large negative areas on **every** interval of center $T$ and half-width $2\log T+O(1)$. Shifting $D$ by a bounded amount changes either area by at most $O(\log T)$, so I use $D$ itself.

There is more information in the upper bound from that proof. The finite hinges are locally absolutely continuous and almost everywhere

$$
D'(u)=e^{-u/2}\big(\vartheta(e^u)-e^u/6\big)-\tfrac32 D(u),
\qquad
\vartheta(x)=\sum_{\substack{p\le x\\p\in\mathcal P}}\log p .
$$

The [difference estimate for the integrated prime sum](ShortWindows.md#3-which-modes-does-each-reading-contain) gives

$$
|D'(u)|\ll (1+u)^2 e^{\alpha u}\qquad(u\ge 1)
$$

almost everywhere, whether or not the supremum is attained. The term $e^{u/2}/6$ has canceled before estimation.

Here is a useful version allowing a different polynomial scale. Fix $a,q>0$, put $Y=\lfloor M(\log M)^{4/q}\rfloor$ and write $u(t)=\log a+q\log t$. Use the inner interval $[u(2M),u(Y/2)]$. Its center $T$ is $q\log M+O(\log\log M)$ and its half-width is $2\log T+O(1)$. The ratio $T/\log M$ tends to $q$.

For either sign and any fixed $0<\xi<\min(q\alpha/4,\varepsilon/4)$, every sufficiently large $M$ therefore supplies a point $u_*$ inside the inner interval with

$$
\pm D(u_*)\ge M^{q\alpha-\xi}.
$$

Otherwise the area would be at most $O(\log T)M^{q\alpha-\xi}$, contradicting its rate. Throughout the outer interval $[u(M),u(Y)]$ the derivative is bounded almost everywhere by $M^{q\alpha+\xi}$ for large $M$. Hence on $[u_*,u_*+M^{-3\xi}]$,

$$
\pm D(u)\ \ge\ M^{q\alpha-\xi}-M^{q\alpha-2\xi}
\ \ge\ \tfrac12 M^{q\alpha-\xi}.
$$

The inner margin $q\log2$ accommodates this shift. In the original sample index the stretch has length at least $2M^{1-3\xi}/q$, by $e^h-1\ge h$. It contains more than $\lceil M^{1-\varepsilon}\rceil$ consecutive integers once $M$ is large. This proves a run for each sign, each above a growing absolute threshold.

Take $a=16,q=2$. The two runs eventually lie strictly on opposite sides of every $b_n$. By [Liu, Theorem 12.2 and Corollary 12.4](https://arxiv.org/pdf/2612.28560#page=42) and holomorphy for this splitting field, failure of condition 1 gives $\alpha>0$. The positive run contradicts condition 3. This proves $3\Rightarrow1$. For the unconditional run of passes, either $\alpha>0$ and the negative run works, or $\alpha=0$ and every integer passes by the triangle result. Neither case is assumed.

Taking $a=1,q=4$ also sharpens the earlier [fourth-power gap estimate](ShortWindows.md#how-long-would-a-run-of-failures-have-to-be). Under failure the runs have length $M^{1-o(1)}$ in the original block $[M,\lfloor M\log M\rfloor]$. The earlier quadratic chord estimate remains useful because it is local and uses only endpoint values.

## How sparse can the tests be?

Fix any positive integer $k$. Condition 1 is equivalent even to (1) holding for every sufficiently large $n=m^k$. In the last proof take $a=16,q=2k$ and use the thresholds $b_{m^k}$. Under failure there is a whole run in the index $m$, even when $k$ is large. One can replace eventual success by condition 3 on that index, with the outer endpoint changed to $\lfloor M(\log M)^{2/k}\rfloor$. The exponent $k$ is fixed before the limiting argument. This does not justify an arbitrarily fast sparse sequence.

## What was verified

The [first scan](check_long_runs.py) checks the stronger continuous triangle bound on $4<X\le1\,024\,000\,000=32000^2$. It uses a segmented sieve, the cubic test, integer upper bounds on logarithms, and the [chord allowance](Triangle.md) between consecutive squares. For $4<X<16$ use that the first split prime is 59. For $k=4,\ldots,32000$ the code proves

$$
\frac{k^4}{12}-\frac{k^3}{6}-A(k^2)>\frac{(2k+1)^2}{48}.
$$

Convexity of $A$ and the upper bound $1/6$ on the second derivative of $X^2/12-X^{3/2}/6$ give the strict inequality throughout every intervening interval. The scan thus certifies (1) for $n=1,\ldots,8000$. The first six instances are also compared by forming both natural numbers literally.

I use the first 16 terms of $2\operatorname{atanh}(t)$ with $0\le t\le1/3$ and round each step upwards at scale $2^{33}$. If $u$ bounds the scaled next power, the remaining series costs at most $9u/(4\cdot33)$. Products are bounded before using signed 64-bit vector arithmetic, and the large weighted sums use arbitrary-size integers.

The [second scan](check_norms.py) uses an odd-only sieve and enumerates the positive coordinates in the ellipse. It bounds each normalized prime by the next point of a mesh of step $2^{-16}$, then uses 32 terms of $-\log(1-t)$ with $t\le1/2$ and an upper tail $2t^{33}/33$. The rounding scale is $10^{12}$. It repeats the chord test with these separate bounds. The final comparison tests membership of every cubic hit in the ellipse set and equality of their cardinalities.

Both scans counted **52,005,085 rational primes** and **8,667,073 completely split primes**. The two sets of split primes agreed. These are finite checks. The analytic assertions above remain written proofs. Run both scripts with Python 3, NumPy and assertions enabled. The [Lean checks](Checks.md) cover the algebraic conversion, the gap estimate, and selected steps in the area argument.
