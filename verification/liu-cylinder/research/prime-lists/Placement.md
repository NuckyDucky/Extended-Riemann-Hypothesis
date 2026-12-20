# Choosing sharp starts with negative centered excess

Here I choose positions. I keep the original rectangular intervals, all prime powers above the cutoff, and the prescribed normalized heights. This calculation gives a family on which the estimate holds without averaging the output. Liu's supremum also includes the other placements.

Let $K\ge23$, $0<\beta\le1/10$, $B=\beta(1-e^{-\beta})$. In the splitting field of $X^3-X-1$ I obtain the following consequences of [the positive average](PositiveAverage.md).

* For any $N$, ordered list of labels and nonnegative normalized heights $b_i$, there are starts in that order with gaps at least $2\beta$, total length $O_{K,\beta}(N)$, and
  $$
  P-M\le-\frac{B}{6}\sum_i b_i^2 .
  $$
* For every original admissible list in $[0,T]$, one can increase gaps between consecutive blocks while keeping all block interiors rigid. The total extra length is $O_{K,\beta}(T\log\log T/\log T)$ as $T\to\infty$. The resulting list satisfies
  $$
  P-M\le O_{K,\beta}(\sqrt T)\sum_i b_i^2.
  $$

In both statements raw heights change with starts according to $n_i=b_i e^{t_i/2}$. The second assertion permits moving intervals a distance $o(T)$, which can still change the arithmetic by a large amount.

## A negative translate at every merger

Denote the symmetrized centered pair kernel by $\mathcal K_c$. The positive average actually gives a strict margin

$$
(g*\mathcal K_c)(x)\le -a e^{-|x|/2},\qquad
|\mathcal K_c(x)|\le A e^{|x|/2}
$$

for constants $a,A>0$. Indeed the deleted powers of $2$ give the identity at multiples of three and turns otherwise. Odd powers of $5$ give transpositions. For each class choose such a power with $|j\log p-|x||$ bounded independently of $x$. Its coefficient is bounded below by a positive constant times $e^{-|x|/2}$, and $g*H$ has positive minimum on the resulting compact interval. For the second bound sum $\log p$ over $p^j\le e^{|x|+\beta}$ by the elementary Chebyshev estimate, using $p^{-j/2}\le e^{-(|x|-\beta)/2}$ on the support.

At a merger put a left group and a right group in prescribed order. For all cross pairs let $x_{ij}\in[0,D]$ be their separations at the nominal placement. Translate the right group by $u$. With $V=\sum_{i\in L,j\in R} b_i b_j$, write

$$
Q(u)=\sum_{i\in L,j\in R} b_i b_j\mathcal K_{\tau_j\tau_i^{-1}}(x_{ij}+u).
$$

Evenness of $g$ gives $\int g Q\le -a e^{-D/2}V$. On $|u|>r$ the integral in absolute value is at most $A' e^{D/2-c e^{r/2}}V$ by the double-exponential tail. Thus if $ce^{r/2}>D+\log(2A'/a)$ the minimum on $[-r,r]$ is strictly negative for $V>0$. For $V=0$ any shift works.

The search for this minimum uses real prime windows only. Between contacts and window boundaries $Q''=Q/4$, so a negative minimum cannot lie in an open smooth piece. A peak alone gives a downward derivative jump. It suffices to test the two endpoints and the finitely many offsets where a contributing prime power lies at a window shoulder. All separations in the search below are positive. No value of $g$ is needed to select the minimum.

## Rigid packets and the total length

Use leaves of width $L\ge0$ containing rigid packets of starts in $[0,L]$, padding the number of packets to the next power of two with empty leaves. At merger level $k=1,2,\dots$ let

$$
r_k=A_0+2\log(1+L)+4k,\qquad
D_0=L,\qquad D_k=2D_{k-1}+2\beta+2r_k .
$$

The right child's nominal offset from the start of the left child is $D_{k-1}+2\beta+r_k$. Every shift in $[-r_k,r_k]$ leaves the boundary gap at least $2\beta$. All separations are at most $D_k$. Since $\sum k2^{-k}=2$, we have $D_k\le C 2^k(1+L+A_0)$ for an absolute constant $C$. Also $e^{r_k/2}=e^{A_0/2}(1+L)e^{2k}$. A fixed sufficiently large $A_0$ therefore meets the strict margin condition at every level. Choose a minimizing shift at each merger. Each pair in different leaves contributes at exactly one merger, whose total contribution is nonpositive.

For the first assertion use one site per leaf and $L=0$. The only remaining terms are the diagonal contributions $-Bb_i^2/6$.

For the second assertion take $L=\log T$ for large $T$ and split the original start axis into successive half-open blocks of length $L$. Use the original within-block coordinates as the leaves. Put empty padding at the end. All gaps between consecutive occupied blocks can only increase. The extra length before the last nonempty block is bounded by the sum of the inserted gaps, at most

$$
O\left((1+T/L)\sum_{k\ge1}2^{-k}(2\beta+2r_k)\right)
=O((1+T/L)(1+\log(1+L))).
$$

The last occupied block need only extend through its final interval. Within each leaf, separation bounds the number of starts per unit shell by a constant depending on $\beta$. Each absolute row sum is at most $O(\sum_{j=0}^{\lceil L\rceil}e^{j/2})=O(\sqrt T)$. The inequality $2b_i b_j\le b_i^2+b_j^2$ finishes the estimate.

The proof controls a favorable placement and its energy exactly as stated. The uniform problem is whether the original positions can realize a much larger positive value. [Prime contacts](PrimeContacts.md) address that maximum directly.
