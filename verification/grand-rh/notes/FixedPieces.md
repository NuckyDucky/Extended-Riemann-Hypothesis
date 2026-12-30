# Two pieces from one fixed instruction library

I want one library that can carry every permitted pair of seam heights. Take heights $0,1,\ldots,m$, $m\ge1$. One move must realize any $x\to y$ except $0\to0$. Use exactly two nonempty pieces from the **same** library, with repetition allowed. Each instruction has one fixed spelling in $C=+1,T=0,S=-2$. Starting at $x$, every letter before the final one must leave a strictly positive height, including the join between pieces. The peak counts endpoints. Width is the largest number of letters in one piece.

**Result.** The library size can fall from $2m+1$ single-piece differences to order $\sqrt m$. For $m\ge5$ the construction below uses at most $2\sqrt{2m}+O(1)$ pieces, with simultaneous optimal width $\lceil m/2\rceil$ and peak $m$ if the encoder can choose their order using $x$. The two commands together still have to convey the move. Saving distinct instructions by a square root does not divide the information by a square root.

## 1. What addition permits

Let $A$ be the set of piece weights. Without a peak or width cap, exact feasibility is equivalent to
$$
 [-m,m]\cap\mathbb Z\ \subseteq A+A .
$$
Necessity follows by taking total increments. For sufficiency fix these spellings once.

| Weight | Spelling |
|---|---|
| $u>0$ | $C^u$ |
| $0$ | $T$ |
| $-2j,\ j\ge1$ | $S^j$ |
| $-(2j+1),\ j\ge0$ | $S^jCS$ |

In a representation of $y-x$ put positive pieces first, zero pieces next, negative pieces last. When both pieces are zero, $x=y>0$. A negative piece of magnitude $v$ starts at height at least $v$, reaches its minimum at its end, and never exceeds its initial height except possibly for $-1$. Thus no interior zero occurs. This argument chooses the spelling library from the weights. Arbitrarily supplied spellings of those weights may fail.

Let $N$ count library entries. Although order affects the path, it cannot create a new total weight. Hence
$$
 \binom{N+1}{2}\ge2m+1,\qquad
 N\ge\left\lceil\frac{\sqrt{16m+9}-1}{2}\right\rceil .
$$
Also the numbers of even and odd entries satisfy $N_{\rm even}N_{\rm odd}\ge2\lceil m/2\rceil$ by counting odd differences.

## 2. Optimal width and peak

Set $H=\lceil m/2\rceil$. The move $0\to m$ forces width at least $H$ because only $C$ goes up. Suppose $m\ge5$. Choose $2\le a\le H-1$ near $\sqrt H$, for instance $a=\lceil\sqrt H\rceil$. Set $b=\lceil H/a\rceil$. Take the union
$$
 G=\{0,\pm a,\ldots,\pm(b-1)a,\pm H\},\qquad
 A=G\cup\{\pm(H-i):0\le i<a\}.
$$
The grid $G$ has gaps at most $a$. Adding the interval $[H-a+1,H]\cap\mathbb Z$ covers all integers from 0 through $2H$. Symmetry supplies negative values. The union has at most $2a+2b-1$ elements, none equal to $-1$. Use the spellings in section 1. They all fit width $H$. For an exact common width pad positive pieces on the right with $T$, negative pieces on the left, and use $T^H$ for zero.

For difference zero use $T,T$ before padding. For nonzero differences only mixed signs need an extra check. Given $+u,-v$, put the negative piece first if $x>v$. Otherwise put the positive piece first. In the latter case the peak is at most $x+u\le v+u\le2H$. If $2H=m+1$, exceeding $m$ would require $u=v=H$, a zero difference. In the former case the middle height is strictly positive and the peak is at most $\max(x,y)$. This proves the sharp peak $m$.

For $m=1,2$ the library $S,T,C$ works with width 1 and peak $m+1$. For $m=3,4$ use $S,CS,T,C,CC$ with width 2 and peak $m$, as checked below. Peak 2 is necessary for $1\to0$ by strict positivity and the final down-step. Peak 3 is necessary for $2\to1$ because its first active letter must be $C$.

## 3. If the order is fixed by the difference

For $m\ge2$ the common spelling of difference $-1$ must begin actively with $C$ to carry $2\to1$. Applied at $m$, this forces peak at least $m+1$. The section 2 library for $m\ge5$ still works in the fixed positive-first order at peak at most $m+H$.

A tighter peak cap changes the counting problem. If the peak is at most $m+R$, a positive difference $d=u-v$ from mixed signs must use $+u$ first to work at zero. Starting at $m-d$, this reaches $m+v$, so $v\le R$. A negative mixed difference must finish with the negative piece to end at zero, so starting at $m$ gives $u\le R$. For $P$ distinct positive weights and $Q$ distinct negative weights,
$$
 m\le P(P+1)/2+P(1+R),\qquad
 m\le Q(Q+1)/2+Q(1+R).
$$
Consequently $N\ge2\sqrt{2m}-O(1+R)$.

Peak $m+1$ and width $H$ are possible in this fixed-order model with $N\le4\sqrt m+O(1)$. For $m\ge3$ use a nonnegative grid from 0 to $H$ of step $a=\lceil\sqrt{H/2}\rceil$, including $H$, together with the first and last $a$ integers of $[0,H]$. Its pair sums cover $[0,H]$ by the lower interval and $[H,2H]$ by the upper interval. Include also the negatives of all these weights. Use same-sign representations, putting a zero after a positive or before a negative. Only the spelling $CS$ can add an extra unit of peak. For $m=1,2$ the three one-letter pieces suffice.

## 4. Finite check

For width $H$ and the optimal peak of section 2, allowing the order to depend on $x$, the minimum counts from exhaustive enumeration are

| $m$ | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| $N$ | 3 | 3 | 5 | 5 | 5 | 5 | 6 | 6 | 7 | 7 | 8 | 8 |

The section 1 spellings minimize length by counting $C$ and $S$. Except for weight $-1$ their heights stay between the endpoints, with strict positivity whenever the boundary conditions permit it. A zero-weight piece can be replaced by $T$ because its coincident endpoints include the strictly positive join. For weight $-1$ use both $CS$ and $SC$ as candidates. Any feasible spelling starting actively with $C$ admits replacement by $CS$. Starting actively with $S$ requires initial height at least 3 and admits replacement by $SC$. Thus no other spelling improves coverage. I therefore test only these canonical candidates. The [exact verifier](../checks/BudgetTest.py) searches libraries by increasing size. For each ordered pair it records a bit mask of feasible moves, then tests whether the union covers all required bits. The [saved output](../checks/BudgetTest.json) gives a minimizing library at each m, together with all 168 scripts when m is 12.

For example, the eight entries at $m=12$ are $T,C,C^3,C^5,C^6,SS,SSCS,SSSCS$. The script separator in the output marks a join. It contributes no letter and permits no reset.

## 5. More than two slots

For $\ell\ge1$ pieces from the same library, counting multisets requires
$\binom{N+\ell-1}{\ell}\ge2m+1$. Conversely take the least odd $q\ge(2m+1)^{1/\ell}$ and include $0,\pm t q^i$ for $1\le t\le(q-1)/2,\ 0\le i<\ell$. Balanced base $q$ fills the interval through $(q^\ell-1)/2$ in both directions. Sorting by sign works as in section 1. This gives $1+\ell(q-1)$ instructions. It controls the library size but may require wide pieces.

For fixed $\ell\ge3$ and large $m$ even optimal width and peak are compatible with $N=O_\ell(m^{1/\ell})$. Put $H=\lceil m/\ell\rceil,\ D=2H,\ q=\lceil D^{1/\ell}\rceil,\ Q=q^{\ell-1}$. Eventually $Q\le H-1$. Use both signs of $H-z$ for the following digits $z$.

* The low digits are $tq^i$ for $0\le t<q,\ 0\le i<\ell-1$.
* The high grid consists of the multiples of $Q$ in $[0,D]$ and $D$. Replace any grid point $H-1$ or $H+1$ by its two immediate neighbors. The gaps remain at most $Q$.

For $j=0,\ldots,\ell-1$ start with $j$ anchors $+H$ and $\ell-j$ anchors $-H$. Vary one negative anchor by adding a high digit. Give every other anchor a distinct low place, adding a low digit at a negative anchor and subtracting one at a positive anchor. The signed low deviations fill $Q$ consecutive integers containing zero, by reflecting the affected digits $t\mapsto q-1-t$. The high grid therefore fills every offset from 0 through $D$, bridging consecutive anchor sums. Together they cover $[-\ell H,\ell H]$.

This library has at most $2\ell(2m/\ell)^{1/\ell}+O_\ell(1)$ entries and avoids weight $-1$. To keep peak $m$, while both signs remain take a positive piece if it fits, otherwise take a negative one. In the latter case the current height exceeds $m-H\ge H$, so the step stays strictly positive. A single remaining sign moves monotonically at the joins toward the prescribed endpoint. Insert zero pieces at any positive join or positive outer endpoint. The lower bound on width follows again from $0\to m$.

These are combinatorial constructions for prescribed letters. Applying them to actual primes requires a supply of the specified classes in order. They give no estimate for the cumulative contribution of omitted primes.
