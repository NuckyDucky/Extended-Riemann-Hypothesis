# A full turn on the prime cylinder

*Nick Scott · Research note · 19 December 2026*

Two levels made me look at the height. At $5$ and $13^2=169$ the three signed readings all vanish. Repeating the measurement at twice, four times or eight times the level leaves them zero. The point counts do this instead.

| Base $n$ | $n$ | $2n$ | $4n$ | $8n$ | Rise of either count |
|---|---|---|---|---|---|
| $5$ | (0,0) | (0,0) | (0,0) | (0,0) | 0 |
| $169$ | (2,2) | (4,4) | (6,6) | (8,8) | 6 |
| $59$ | (4,0) | (0,4) | (4,4) | (8,4) | 4 |
| $236$ | (4,4) | (8,4) | (4,8) | (8,8) | 4 |

At $236$ the first signed reading vanishes but the next two are $4,-4$. At $169$ there is no angular signal at all, yet the counts keep rising. These distinctions matter when we take powers of Frobenius.

## 1. What the camera measures

Write $A(n),B(n)$ for the numbers of **all** integer pairs, including signs, on
$$
 Q_A(x,y)=x^2+xy+6y^2=n,\qquad Q_B(x,y)=2x^2+xy+3y^2=n .
$$
**Why these two shapes?** Regard a centered ellipse as $ax^2+bxy+cy^2\le 1$. Its area is $2\pi/\sqrt{4ac-b^2}$. Measure the greatest squared projection in each of the three old paint directions. With $4ac-b^2=23$ the readings in directions $(1/2,\pm\sqrt{3}/2)$ are $(c+3a\mp\sqrt{3}b)/23$. Setting them equal to $(9\mp\sqrt{3})/23$ forces $b=1$ and $c=9-3a$. The determinant condition becomes $(a-1)(a-2)=0$. Thus exactly the two forms above remain. The horizontal reading $4c/23$ distinguishes them. [Lean checks the attained maxima and both implications](EllipseShadows.lean). These are squared support readings of a whole ellipse. They differ from the three signed count differences below.

Put $D=A-B$ and $M=A+2B$. For $q=2$ or $3$ the exact transfer is
$$
 \begin{aligned}
 A(qn)+A(n/q)&=2B(n),\\
 B(qn)+B(n/q)&=A(n)+B(n),
 \end{aligned}\qquad (1)
$$
where a nonintegral argument gives zero. For example the two maps $(x,y)\mapsto (2x,y),(-2x-y,y)$ carry the second ellipse to the first at level $2n$. Their images cover the target and intersect on the points with both coordinates even. Dividing these points by two gives the predecessor $A(n/2)$. This explains the correction in the first row. The [two](EllipseLattice.lean) and [three](EllipseTriple.lean) calculations check both rows.

The [difference](EllipseCycle.lean) and the [weighted sum](EllipseRise.lean) satisfy different equations. With $P_q(n)=M(qn)-M(n)$,
$$
 \begin{gathered}
 D(n)+D(qn)+D(q^2n)=0,\qquad D(q^3n)=D(n),\\
 M(q^k n)=M(n)+kP_q(n),\\
 (A(q^3n),B(q^3n))=(A(n),B(n))+P_q(n)(1,1).
 \end{gathered}\qquad (2)
$$
If $q\nmid n$ then $P_q(n)=M(n)$. This qualification explains the last line of the table. In general $P_q(qn)=P_q(n)$.

Set $(a,b,c)=(D(n),D(qn),D(q^2n))$. The [original cylinder coordinate](EllipseHelix.lean) is
$$
 Z=c+i(a-b)/\sqrt3 .
$$
These three numbers sum to zero, so the third signed projection is determined by the other two. Moving one step cycles the slots and multiplies $Z$ by $e^{-2\pi i/3}$, with positive angles counterclockwise. From the side, any one projection of the smoothly rotating triangle is a sine wave with a phase offset. In the movie green follows the third vertex. The arithmetic fixes the discrete turns. Smooth motion between samples is a drawing choice.

For the same starting level with $q\nmid n$ the [ordered quaternion triangle](EllipseHelix.lean) has
$$
 \Re Q_2=\tfrac32 D(n)^2,\qquad (Q_3)_{\mathbf j}=D(n)^3 .
$$
The cubic coefficient preserves the sign. Both coefficients vanish at either flat row in the table. The height is an independent measurement.

## 2. Recovering the class

For any prime $p\ne23$ the pair at $p$ is one of $(4,0),(0,0),(0,2)$. Label these respectively by the identity, a transposition and a three-cycle in $S_3$. Given only $n=p^k$, we can read the class of the $k$th power of this label.

| Observation | Class |
|---|---|
| $D(n)>0$ | Identity |
| $D(n)\le0$ and $A(8n)=A(n)$ | Transposition |
| $D(n)\le0$ and $A(8n)>A(n)$ | Three-cycle |

This gives a conjugacy class, so the two orientations of a three-cycle remain together. The [histogram theorem](EllipseRead.lean) proves equality of the number of conjugators for every one of the six targets and every $k\ge0$. Its proof starts from the lattice. [Reduction](EllipseReduction.lean) handles a square root of $-23$ modulo $p$. [Determinants](EllipseTransfer.lean) identify the two index-$p$ images and their overlap. In the [second form](EllipseForms.lean) a reflected source really occurs. The map $(x,y)\mapsto(x,-y)$ reverses the sign of the mixed term and induces a bijection on the corresponding level sets. [The other cases](EllipseInert.lean) handle the absence of a square root at an odd prime and the exceptional multiplier $23$. The maps for $2$ are explicit.

Here is the recurrence obtained by [putting these cases together](EllipsePrimeLaw.lean). For $p\nmid m$ and $p\ne23$ the multipliers in $D(p^km)=d_kD(m)$ and $M(p^km)=m_kM(m)$ are

| Label at $p$ | $d_k$ | $m_k$ |
|---|---|---|
| Identity | $k+1$ | $k+1$ |
| Transposition | $1,0$ repeating | $1,0$ repeating |
| Three-cycle | $1,-1,0$ repeating | $k+1$ |

The lists begin at $k=0$. At $23$ both raw counts are unchanged on multiplying a level by $23$. The starting counts are $(A(1),B(1))=(2,0)$. The table and $P_2(n)=0\Longleftrightarrow M(n)=0$ for $n>0$ give the decoder, even at powers of two.

**One ellipse suffices.** On all levels $2D(n)=2A(n)-A(qn)-A(n/q)$. At a prime power choose $q=2$ for odd levels and $q=3$ for even levels. Then $q\nmid n$, and [two samples](EllipseLens.lean) give
$$
 2D(n)=2A(n)-A(qn),\qquad M(n)=A(n)+A(qn).
$$
We can use the sign of the first expression and the vanishing of the second. This works without supplying the base prime or exponent to the decoder. The guarantee about conjugacy classes applies on prime powers.

**The arithmetic identification.** The theorem of [Serre, *Lectures on N_X(p)*, section 2.1.2](https://www.college-de-france.fr/media/jean-pierre-serre/UPL9140953003901187132_14___Lectures_on_N_X.pdf#page=16) identifies the classes at unramified primes with the factorization types of $X^3-X-1$. This input is used in writing. The Lean theorems above start from the two integer counts and prove the power rules. We use no zero hypothesis or height inequality.


## 3. The term two exponents back

A simpler formula appears when we want **linear** readings. For a prime $p$ put $\chi_p=M(p)/2-1$. For $k\ge1$ put
$$
 \widetilde A_k=A(p^k)-\chi_p A(p^{k-2}),\qquad
 \widetilde B_k=B(p^k)-\chi_p B(p^{k-2}).
$$
The predecessor term is zero at $k=1$. At $k=2$ we use the actual unit counts $2,0$. For example $A(5^2)=2$, $\chi_5=-1$ and $\widetilde A_2=4$. For $13^2$ the same raw count $2$ has $\chi_{13}=1$ and $\widetilde A_2=0$. This is where the sign matters.

Let $h(g,c)=\#\{s\in S_3:sgs^{-1}=c\}$, $\epsilon$ be the sign and $u$ the paint $(-2,0,1)$ in the order identity, transposition, three-cycle. With $g$ the label at $p\ne23$, the three rows of the recurrence give
$$
 \begin{aligned}
 \widetilde A_k-\widetilde B_k&=-2u(g^k),\\
 \widetilde A_k+2\widetilde B_k&=2(1+\epsilon(g^k)),\\
 2h(g^k,c)&=2+(\widetilde A_k+2\widetilde B_k-2)\epsilon(c)
               -(\widetilde A_k-\widetilde B_k)u(c).
 \end{aligned}
$$
In particular $3\widetilde A_k=2h(g^k,e)$. The [proof](EllipseCorrection.lean) numbers the exponents from $k-1$. At $23$ the corrected pair is $(2,0)$ for every exponent. The last right hand side becomes $h(e,c)+h(\tau,c)$ for a transposition $\tau$. Dividing by two gives the inertia average.

Here is how to use the result for the splitting field $W$. At an unramified prime the coefficient of $p^{-ks}$ in $-\zeta'_W/\zeta_W$ is $6\log p$ if the residue degree divides $k$, zero otherwise. At $23$ the reduced cubic has a double root and a simple root. The discriminant has valuation one, so inertia is generated by a transposition. Its normalizer in $S_3$ has order two. Hence the residue degree is one and the coefficient is $3\log 23$. With the arithmetic identification above, this gives one formula at **every** prime power,
$$
 \boxed{\Lambda_W(p^k)=\tfrac32\,\widetilde A_k\log p.}
$$
The Euler factor interpretation here is a written deduction. It yields, for every finitely supported weight $f$ on the positive integers,
$$
 \sum_{m\ge1}\Lambda_W(m)f(m)
 =
 \tfrac32\sum_p\log p\left(
 \sum_{j\ge1} A(p^j)f(p^j)
 -\chi_p\sum_{j\ge0}A(p^j) f(p^{j+2})\right).
$$
The [finite sum theorem](EllipseWindow.lean) checks the reindexing in Lean for arbitrary real weights and a separate exponent cutoff at each prime, starting from the conjugacy counts and the inertia value at $23$. Both measurements needed for $\chi_p$ can be taken on $A$ using the two samples in Section 2. With a prime-only weight the second sum disappears. This separates the main prime measurement from the contribution at squares and beyond.

## 4. Two rotations and the opposite strokes

Write $R(n)=M(6n)-M(2n)-M(3n)+M(n)$. Use the first formula in (2) on each axis and the affine law for $M$ twice. For every $i,j\ge0$,
$$
 \begin{aligned}
 D(8^i27^j n)&=D(n),\\
 A(8^i27^j n)&=A(n)+iP_2(n)+jP_3(n)+3ijR(n).
 \end{aligned}
$$
The same increment works for $B$. If $\gcd(6,n)=1$ the three quantities $P_2,P_3,R$ equal $M(n)$. Even when $2$ or $3$ divides the level, [the mixed increment](EllipseOccupancy.lean) is nonnegative for $n>0$ and vanishes exactly when both shells are empty.

Now record $a_k=A(216^k n)$. By the [two-axis calculation](EllipseMixed.lean), $\Delta^2 a_k=6R(n)$ and $\Delta^3 a_k=0$, with $\Delta a_k=a_{k+1}-a_k$. For $n=169$ we get

| Row | Values |
|---|---|
| Counts | 2, 32, 98, 200 |
| First differences | 30, 66, 102 |
| Second differences | 36, 36 |
| Third differences | 0 |

Use the earlier [quaternion paint](PaintSecond.lean) with central $w$, $w^3=0$ and $w^2\ne0$. Form
$$
 J_k=\Delta^2 a_k+w\Delta a_k+w^2a_k.
$$
The [translation and opposite strokes](EllipseJet.lean) obey
$$
 J_{k+1}=J_k(1+w),\qquad
 J_k(1+w\mathbf i)(1-w\mathbf i)-J_k=6R(n)w^2.
$$
At $169$ the second-order coefficient is $36$. At $5$ it is zero. This gives the missing test when the rotating triangle has collapsed. On a prime power first test whether the signed cubic coordinate is positive, choosing the multiplier as in Section 2. If it is positive take the identity. Otherwise equality after the opposite strokes gives a transposition, and inequality gives a three-cycle. [Lean proves this rule](EllipsePaint.lean) at all unramified prime powers.

## 5. Any number of independent turns

Take a positive starting level $n$. For every $d\ge1$ and every cutoff $K$, we can choose $d$ distinct primes all greater than $\max(K,n)$, each obeying (1). Here is the [elementary supply argument](EllipseSupply.lean). A positive integer represented by $Q_B$ must have at least one prime divisor that rotates the two readings. Otherwise one can strip off a principal prime, a pair of inert prime factors or $23$, preserving representability by $Q_B$, until one reaches the impossible $B(1)>0$. To avoid any prescribed finite initial segment, take $y$ odd and divisible by all its odd primes. The represented integer $8+2y+3y^2=Q_B(2,y)$ is odd and congruent to $8$ at every one of those odd primes.

Let $L$ be the product of the chosen primes and put $n_k=nL^{3k}$. Each axis makes $k$ full turns. [Induction over the primes](EllipseTower.lean) gives
$$
 D(n_k)=D(n),\quad M(n_k)=(3k+1)^d M(n),\quad
 3A(n_k)=(3k+1)^d M(n)+2D(n).
$$
In particular for $a_k=A(n_k)$ the [exact difference law](EllipseDegree.lean) reads
$$
 \boxed{\Delta^d a_k=3^{d-1} d!\,M(n),\qquad \Delta^{d+1}a_k=0.}
$$
This order is sharp on every occupied shell. On an empty shell the entire sequence is zero. The dimension here counts independently chosen prime multipliers. The ellipses themselves are still planar.

We can put this whole sequence into the [original upper triangular quaternion matrices](PaintOrders.lean). In size $d+1$ let $w$ have ones immediately above the diagonal and zeros elsewhere. Write
$$
 J_k=\sum_{i=0}^d w^i\Delta^{d-i}a_k.
$$
Then $J_{k+1}=J_k(1+w)$. The first row of $J_k$ stores the differences down to $a_k$ itself. For any quaternion $\xi$ with $\xi^d=-1$ the [charged measurement](EllipseLayers.lean) gives
$$
 J_k(w\xi)^d=-3^{d-1}d!\,M(n)\,w^d,\qquad J_k w^{d+1}=0.
$$
The sign survives in a single entry, at the top right. On an occupied shell it is nonzero at every step. At $d=2$ this agrees with the three coefficients in Section 4 when $\gcd(6,n)=1$, with the negative sign for the charged square versus the positive sign for opposite strokes.

## 6. Independent check and scope

The [finite replay](../prime-lists/ellipse_replay.py) enumerates the lattice points directly. Independently it computes Frobenius orders by powering $T$ in $\mathbb F_p[T]/(T^3-T-1)$, treating $23$ separately. Run `python ellipse_replay.py --limit 16777216` with NumPy. Through $2^{24}$ there are $1{,}078{,}555$ prime powers counting first powers. The predicted coefficients after division by $\log p$ are

| Coefficient | Number of powers |
|---|---:|
| 0 | 898,646 |
| 3 | 5 |
| 6 | 179,904 |

Among odd unramified powers, the triple of signed waves was identically zero for 539,141 transpositions and 194 three-cycles. This is a finite cross-check. The general statements about lattice counts are proved in Lean. The first-prime identification and field interpretation were specified separately above.

In the [signed block test](../abel/SBP-Blocks.md) these counts can now supply the arithmetic weights directly. Control of the total centered sum across arbitrarily late blocks is a further question. Exact recovery at each prime power does not by itself estimate cancellation between different primes.
