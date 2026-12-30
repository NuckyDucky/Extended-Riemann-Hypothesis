# When the more expensive word becomes cheaper after squaring

[Running energy](Energy.md) · [Cubic labels and prime supply](MatchingBudget.md) · [Eight branches](EightLimits.md)

I compare two words before and after multiplying each by itself. The price reverses even when both words have the same number of each letter. I use multiplicative convolution of prescribed finite words. At addresses $2^j$, write $P(z)=\sum_j a_jz^j$, $q=1/2$, and use
$$
 E(P)=\sum_{i,j}a_i\overline{a_j}q^{|i-j|}
     =\mathcal M(|P|^2),\qquad
 \mathcal M(f)=\int_{\mathbb T}f(z)K_q(z)\,d\mu(z),\qquad
 K_q(z)=\frac{1-q^2}{|1-qz|^2}.
$$
Here $\mu$ is normalized arc length. The identity follows by expanding the geometric series. The kernel lies between $1/3$ and 3. Multiplication of addresses adds exponents, so the coefficients of $P^s$ include **all** ordered products at each address. Repeated squaring gives $s=2^k$. The results below apply to every positive integer $s$.

## 1. A reversal that persists

For nonzero words A and B define $R_s=E(A^s)/E(B^s)$. Cauchy–Schwarz gives log-convexity of the $B$ moments and hence
$$
 \frac{R_{s+1}}{R_s}\le
 \|A\|_\infty^2\frac{E(B)}{E(B^2)}.                                             \tag{1}
$$
Indeed $E(A^{s+1})/E(A^s)\le\|A\|_\infty^2$, while $E(B^{s+1})/E(B^s)$ is nondecreasing. It suffices that $R_1>1>R_2$ and that the right side of (1) is at most 1.

For length $N$, the alternating word $B=\sum_{j=0}^{N-1}(-z)^j$ uniquely minimizes the initial energy among sign words, up to global sign. Indeed
$$
 q^{|i-j|}=(1-q)^2\sum_{L>|i-j|}(L-|i-j|)q^{L-1}.
$$
Each summand counts the length-$L$ integer intervals containing both indices. Thus the energy is a positive sum of squared interval totals, extending the word by zero. Alternation minimizes each total in absolute value by parity. Equality on all interior intervals of length 2 forces alternation.

Take the Rudin–Shapiro pair $P_0=Q_0=1$ and
$$
 P_n=P_{n-1}+z^{N/2}Q_{n-1},\qquad Q_n=P_{n-1}-z^{N/2}Q_{n-1},\qquad N=2^n .
$$
On the circle $|P_n|^2+|Q_n|^2=2N$. Choose $A$ to be the member of larger initial energy. Then
$$
 N\le E(A)\le N+4,\qquad
 E(B)=N/3+\tfrac49(1-(-1/2)^N).
$$
The first bounds follow from the cross term in section 2. The last formula follows by summing over lags. The triangular coefficients in $B^2$ give $E(B^2)\ge(2N^3+N)/9$. Thus for $N\ge4$
$$
 R_2\le\frac{18(N+4)}{2N^2+1},\qquad
 \frac{R_{s+1}}{R_s}\le\frac{2(3N+4)}{2N^2+1}<1 .
$$
The first bound implies reversal for $N\ge16$. At $N=8$, the word $A=(1,1,1,-1,-1,-1,1,-1)$ gives

| Word | Initial energy | Energy after squaring |
|---|---:|---:|
| $A$ | $523/64$ | $755321/8192$ |
| $B$ | $199/64$ | $951473/8192$ |

Hence for **every $N=2^n\ge8$** the initially more expensive word wins at every integer power $s\ge2$.

The [exact verifier](../checks/BudgetTest.py) and its [saved output](../checks/BudgetTest.json) compare the alternating word and $Q_n$ at odd n from 1 through 11. They also prepend a positive letter to both words as a separate experiment. At length 9 the prefixed comparison does **not** reverse on squaring. The estimates above concern the original words.

## 2. The exact leading constant after squaring

Put $u_n=|P_n|^2-N$, $V_n=\mathcal M(u_n^2)$, $V_0=0$, and
$$
 F_n(z)=z^{N/2}P_{n-1}(1/z)Q_{n-1}(z).
$$
This polynomial begins at degree 1. On the circle $u_n=F_n+\overline{F_n}$. Thus $\mathcal M(u_n)=2F_n(q)$ and $|F_n(q)|\le q/(1-q)^2=2$. Since $|F_n|^2=(N/2)^2-u_{n-1}^2$,
$$
 V_n=N^2/2-2V_{n-1}+2F_n(q)^2,\qquad
 E(A^2)=N^2+4N|F_n(q)|+V_n .
$$
Subtract $N^2/3$ from the recurrence. The resulting error satisfies a recursion with multiplier $-2$ and bounded forcing, giving $V_n=N^2/3+O(N)$. For the denominator use
$K_q-1/3=(2/9)|1+z|^2K_q$ and $(1+z)B=1-(-z)^N$. The cross term between the two translated copies of $B$ gives
$$
 E(B^2)=\frac{2N^3+N}{9}+\frac49\big(E(B)+qB(q)^2\big).
$$
Consequently
$$
 R_1\longrightarrow 3,\qquad
 \boxed{R_2=6/N+O(N^{-2}).}
$$

For odd $n\ge3$ the more expensive member is $Q_n$. The leading coefficient of $P_{n-1}$ is negative, so $P_{n-1}(2)<0$, while $Q_{n-1}(1/2)>0$ since its constant coefficient is 1. Thus $F_n(q)<0$. In this case $Q_n(1)=0$ and $|Q_n(-1)|^2=2N$ by the recursion. The two words have identical sign counts. At fixed such $N$,
$$
 \lim_{s\to\infty} R_s^{1/s}=2/N
$$
by the limit of $L^{2s}$ norms and full support of the kernel.

## 3. Higher powers

For all $N\ge2,\ s\ge1$ a bound uniform in both parameters is
$$
 R_s\le\frac32 (N+4)\sqrt{\frac{\pi(2s+1)}6}
                 \left(\frac2N\right)^s .                                    \tag{2}
$$
In fact $E(A^s)\le(2N)^{s-1}(N+4)$. On $|t|\le\sqrt{24}/N$ the sine quotient gives
$|B(-e^{it})|\ge N(1-N^2t^2/24)$, using $\sin u\ge u-u^3/6$ for $u\ge0$. Integrating this lower bound to power $2s$ with kernel at least $1/3$ gives
$$
 E(B^s)\ \ge\ \tfrac13 N^{2s-1}\sqrt{6/\pi}\,
 \frac{\Gamma(2s+1)}{\Gamma(2s+3/2)}
 \ \ge\ \tfrac13 N^{2s-1}\sqrt{\frac6{\pi(2s+1)}}.
$$
The last inequality is Cauchy–Schwarz in the gamma integral.

For each **fixed** positive integer $s$, the more precise asymptotic is
$$
 R_s\sim\frac{3\cdot2^s}{(s+1)I_s}N^{1-s},\qquad
 I_s=\frac1{2\pi}\int_{\mathbb R}\left|\frac{\sin(t/2)}{t/2}\right|^{2s}dt.       \tag{3}
$$
For $B$, rescale the angle around $-1$ by $1/N$. The normalized sine quotient is bounded by $\min(1,\pi/|t|)$ on the rescaled interval, giving $E(B^s)\sim I_s N^{2s-1}/3$ by dominated convergence.

Here is the extra input for the numerator in (3). The unweighted moment theorem of [Rodgers, Theorem 1.1](https://arxiv.org/pdf/1606.01637#page=2) alone does not justify inserting $K_q$. I use the following extension of [his transfer operator proof, §2](https://arxiv.org/pdf/1606.01637#page=6). In the product in his (5), the first column has the normalized polynomial pair at $\omega^2$, up to a common phase. Its absolute coordinate powers $2s$ are matrix coefficients of a tensor product with $s$ ordinary and $s$ conjugate factors. Only integer spins occur since the center acts trivially. Set $z=\omega^2$.

For each nontrivial integer spin $l$, the matrix for a single factor is $T^l(z)=\tau^l\mathop{\mathrm{diag}}\nolimits(z^{-l},\ldots,z^l)$. Define $S_l f$ by multiplying a Laurent vector by $T^l$, keeping even powers and halving their exponents. In applying Rodgers (9) I take the constant term after all matrix multiplications. The identity holds also for initial vector $f(z)=w(z)v$ with any Laurent polynomial weight, by the same even-power extraction at each stage. Explicitly, if $\mathcal C$ keeps even powers and divides their indices by two, then
$$
 [z^0]\,A(z^2)T^l(z)f(z)=[z^0]\,A(z)\mathcal C(T^l f)(z).
$$
The factors remaining on the left after peeling off the lowest scale have exactly this form. Rodgers proves spectral radius less than 1 on degrees of absolute value below $l$. Starting at degree bound $d$, one step reduces the bound to at most $\lfloor(d+l)/2\rfloor$, eventually at most $l$. On the two extra boundary coefficients the induced maps are $a\mapsto\tau^l_{\cdot,\pm l}a_{\pm l}$ separately. Their nonzero eigenvalues have modulus $2^{-l}$ by the extreme entries of [Rodgers' matrix formula](https://arxiv.org/pdf/1606.01637#page=5). Thus all nontrivial components decay even with a Laurent weight. The trivial component contributes its unweighted Haar moment $1/(s+1)$ times the mean of the weight. Indeed a Haar first column is uniform on the unit sphere in two complex dimensions. Normalizing two independent standard complex Gaussians shows that its first squared modulus is the ratio of one exponential variable to the sum of two independent equal-rate exponentials, hence uniform on $[0,1]$. Uniformly approximate $K_q$ by Laurent polynomials. Each normalized coordinate is bounded by 1, proving $E(A^s)\sim(2N)^s/(s+1)$ for either member. Sections 1 and 2 and the uniform bound (2) are independent of this extension.

## 4. Exact cubic letters with the same counts

Use $C=1,\ S=-2$. Set $\omega=e^{2\pi i/3}$, $U_{0,j}=1$ for $j=0,1,2$, and
$$
 U_{n,j}=\sum_{r=0}^2\omega^{jr} z^{rN/3} U_{n-1,r},
 \qquad N=3^n .
$$
The three squared moduli sum to $3N$. At $z=1$, two applications of the Fourier matrix give 3 times index reversal. For odd $n$ this yields $U_{n,1}(1)=0$. Write $U=U_{n,1}$, and choose $A$ of largest energy among
$$
 A_t(z)=-\omega^t U(z)-\omega^{-t}\overline{U(\bar z)},\qquad t=0,1,2.
$$
All coefficients of $U$ are cube roots of unity, so each $A_t$ has $N/3$ splits and $2N/3$ cycles. Compare it with $B=(-2+z+z^2)\sum_{j=0}^{N/3-1}z^{3j}$. The counts agree.

I get $\|A\|_\infty^2\le12N$, $E(A)\le6N$, and averaging in $t$ gives $E(A)\ge2E(U)$. The three within-block terms of $E(U)$ add to $N$. Each adjacent block pair contributes in absolute value at most $2q/(1-q)^2=4$, and the outer pair at most $4q^{N/3}$. Thus $E(A)\ge 2N-16-8q^{N/3}$. For $B$ the periodic mean product at lags $0,1,2$ modulo 3 is $2,-1,-1$. At lag $j$ the finite sum differs from $N$ times this mean by at most $4j$, giving $|E(B)-6N/7|\le16$.

For the ordinary fourth moment of $B$, let $M=N/3$ and let $b_j$ be the triangular coefficients of $(1+\cdots+z^{M-1})^2$, zero outside their support. The three residue classes of $B^2$ have coefficients $4b_j+2b_{j-1},-4b_j+b_{j-1},-3b_j$. Using $\sum b_j^2=(2M^3+M)/3$ and $\sum(b_j-b_{j-1})^2=2M$ gives
$$
 \int|B|^4\,d\mu=(4N^3+10N)/3,\qquad
 R_2\le\frac{648N}{4N^2+10}<\frac{162}{N}.
$$
This proves reversal for all odd $n\ge5$, and (1) gives strict decrease thereafter. At $n=3$ the maximizing row is $t=0$. Direct multiplication gives

| Word | Initial energy | Energy after squaring |
|---|---:|---:|
| $A_0$ | $1105889587/2^{24}$ | $3528110378464813097/2^{49}$ |
| $B$ | $207832043/2^{23}$ | $1595174261168200121/2^{47}$ |

Here is a separate exact reproduction of that table. The three lists store powers of $\omega$ modulo 3. Run this next to [BudgetTest.py](../checks/BudgetTest.py), using its direct kernel sum and ordinary convolution.

~~~python
from BudgetTest import direct, square
rows = [[0], [0], [0]]
for _ in range(3):
    rows = [[(e+j*r) % 3 for r, block in enumerate(rows) for e in block]
            for j in range(3)]
words = [[1 if (e+t) % 3 else -2 for e in rows[1]] for t in range(3)]
assert max(range(3), key=lambda t: direct(words[t])) == 0
for word in (words[0], [-2, 1, 1]*9):
    print(direct(word), direct(square(word)))
~~~

These values also give $12N E(B)<E(B^2)$. Thus the reversal persists from length 27 onward along the indicated odd powers of 3.

## 5. Which prime interpretation works?

**Powers of a single prime.** The cubic standard trace at powers of one unramified Frobenius element, with the sign convention above and exponents beginning at 1, gives only the repetitions of $S$, $TS$, or $CCS$. At 2 the cubic has no root modulo 2, so it gives $CCS$. The freedom to choose a new class at each power is absent.

For comparison, at this same kernel the three periodic models have leading constants $3\cdot4^s,\ 10/3,\ 6/7$, respectively, multiplying $I_s N^{2s-1}$ for fixed $s$. Indeed each periodic coefficient sequence is a sum of finitely many phases. Each phase contributes a translated geometric sum. On a small arc about its peak the other phases are uniformly bounded, and off all these arcs everything is bounded. The rescaling from section 3 therefore gives the sum of kernel values at the peaks weighted by the corresponding amplitudes to power $2s$. The constant model has amplitude 2 at 1, the second has unit amplitudes at $1,-1$, and the third has unit amplitudes at $\omega,\omega^2$. Their leading ordering stays the same.

**Different selected primes.** The exact kernel at general positive addresses $u,v$ is $\min(u,v)/\max(u,v)=e^{-|\log u-\log v|}$. For a fixed finite word, choose a prime of each requested class with $|\log p_i-\log(X2^i)|\le\varepsilon$, possible for all sufficiently large $X$ by [the class supply estimate](MatchingBudget.md). After $s$ products, each kernel entry changes by at most $2s\varepsilon$, since the common shift $s\log X$ cancels. The absolute energy error is at most $2s\varepsilon(\sum_i|a_i|)^{2s}$. Thus any **finite list** of strict inequalities transfers to suitable selected prime addresses carrying the same labels.

For a fixed list of distinct primes the exponential rate in $s$ changes. Write $f(t)=\sum_i a_i p_i^{it}$. The energy of the $s$-fold convolution is $\int_{\mathbb R}|f(t)|^{2s}dt/(\pi(1+t^2))$ by the elementary Fourier transform of $e^{-|x|}$. Its $s$-th root tends to $\|f\|_\infty^2=(\sum_i|a_i|)^2$. To see the last equality, average $|f|^{2s}$ on expanding symmetric intervals. Unique factorization leaves exactly the squared multinomial terms. Cauchy–Schwarz bounds this mean below by $(\sum_i|a_i|)^{2s}/\binom{s+N-1}{N-1}$. Taking roots proves equality with the triangle bound. Therefore equal multisets give limiting ratio root 1 on distinct prime addresses. This rules out a uniform exponential advantage there.

Finally, the geometric kernel with labels $a_i$ corresponds to prefix jumps $u_i a_i$ under the full-tail normalization of [Energy (1)](Energy.md). Arithmetic jumps $\sqrt p\log p\,a_p$ instead give kernel labels $(\log p)/\sqrt p\,a_p$. The prescribed words and their convolutions do not assert a bound for that prime sum or its L-function.
