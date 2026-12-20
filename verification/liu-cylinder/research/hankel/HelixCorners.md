# The corner that the separate walks miss

*Nick Scott · 19 December 2026*

I can hide the difference between two starts at **any one** of the $2^d$ corners of a box of prime turns. If I read the heights first, I can choose a single corner and recover both counts on the entire infinite grid.

## Seven matches, then a difference

Take $2,3,29$ as the three directions. Start at $393588=13\cdot174^2$ or $1786284=59\cdot174^2$. These are the [two ellipse counts](FullTurn.md) $(A,B)$, including every integer point.

| Multiply by | First start | Second start |
| --- | --- | --- |
| $1$ | (36, 36) | (36, 36) |
| $2,3$ or $29$ | (48, 48) | (48, 48) |
| $6,58$ or $87$ | (64, 64) | (64, 64) |
| $174$ | **(84, 86)** | **(88, 84)** |

Even an infinite walk confined to any two of these three axes misses the difference. The unused exponent stays at $2$ modulo $3$. This extends the [two walks on the torus](HelixTorus.md).

## One face, two signs

Take distinct primes $p_1,\ldots,p_d$ satisfying the [balance identity](EllipseCycle.lean) for the two forms. This is the hypothesis `independent` in [EllipseTower.lean](EllipseTower.lean). Such lists exist in every finite dimension above any fixed cutoff. Define

$$
 M=A+2B,\quad D=A-B,\quad
 w(0)=1,\quad w(1)=-1,\quad w(2)=0,\quad w(j+3)=w(j).
$$

Write $n=m\prod p_i^{e_i}\ne0$ where none of these primes divides $m$. At offset $k\in\mathbb N^d$ the [grid rule](HelixCorners.lean) is

$$
 M_k=M(m)\prod_i(e_i+k_i+1),\qquad
 D_k=D(m)\prod_i w(e_i+k_i).
$$

A corner has $k_i=0$ or $1$. For a nonzero sign pattern the support in each coordinate is read directly from

| $e_i\bmod3$ | Stay | Step | Support |
| --- | --- | --- | --- |
| 0 | $+$ | $-$ | Both |
| 1 | $-$ | 0 | Stay |
| 2 | 0 | $+$ | Step |

The nonzero corners form a face, with alternating signs on every free edge. A vertex and the whole box count as faces here. There are $3^d$ choices of face, each with two orientations. Every choice occurs. Use exponents $0,1,2$ as indicated, and use one of two bases with opposite signs, $59$ and a fresh prime provided by [the supply calculation](EllipseSupply.lean). For a three-cycle prime the initial pair is $(0,2)$. The prime $59$ has pair $(4,0)$ and cannot be one of the balanced axes. Both bases have height $4$.

This gives exactly $2\cdot3^d$ distinct **nonzero sign patterns**, hence $6,18,54$ in dimensions $1,2,3$. The all-zero pattern is separate. The number $18$ also occurred in the two-circle calculation. Here it counts sign patterns on a square. The [Lean classification](HelixFaces.lean) works for all integer starts, including zero.

To hide the difference at a prescribed corner $s$, take $e_i=1+s_i$ and the two bases above. All heights agree. The only corner where either signed reading survives is $s$. Thus any fixed choice that omits a corner can miss a difference, even when it reads both counts at every other corner. This statement concerns measurements on that box.

## Let the heights choose the next measurement

Read $H=M(n)$ and the $d$ heights $M(p_i n)$. The rise $r_i=M(p_i n)-H$ satisfies

$$
 (e_i+1)r_i=H.
$$

If $H>0$ and the rises are positive, this gives every $e_i=H/r_i-1$ exactly. Step once in the coordinates with $e_i\equiv2\pmod3$ and stay in all others. Write $b$ for this corner and measure the one signed number $s=D_b$. Its multiplier $\prod_i w(e_i+b_i)$ is $\pm1$, so

$$
 D(m)=s\prod_i w(e_i+b_i),\qquad
 M(m)=\frac H{\prod_i(e_i+1)}.
$$

The grid rule now gives both counts everywhere by $A_k=(M_k+2D_k)/3$ and $B_k=(M_k-D_k)/3$. The signed sample includes its magnitude. When $H=0$ the grid is zero. When $H>0$ and every rise vanishes, the grid is constant and the starting difference suffices. This includes the empty list of directions.

In the example $H=108$ and each rise is $36$. So the heights tell me to take all three steps. The one remaining measurement gives $-2$ or $4$. In $d$ dimensions this procedure uses at most $d+2$ scalar readings. I later proved that [three adaptive scalar readings suffice and two can fail](HelixReadings.md) when there is at least one direction and offsets are unrestricted. The new argument also gives a shorter triangle on this cube.

[HelixHeights.forecast](HelixHeights.lean) proves the prediction for every offset and every integer start. The [direct check](../prime-lists/helix_corners.py) enumerates ellipse points by the quadratic formula. It checks all eight possible hiding places in the cube, all 54 nonzero pictures and 32,256 predictions on positive starts, with separate tests at $-1,0,1$. The proof concerns exact representation counts. It places no estimate on the size of a prime sum.
