# Which directions do we need to watch?

At height 220, sixteen visible grids open at $(80,70)$. Watch just one doubling. If the height rises to 240, **three grids remain**. Their two counts agree through every doubling, however long we watch. A single step in another direction can be more informative than the rest of that infinite walk.

The [two starting integers](HelixSlots.md) from the [interactive comparison](../../../../site/widgets/helix-slots/index.html) are among those three. Their first tripling gives heights 440 and 330. The third possible grid has the same tripling as the first and separates along 29.

## Recovering a whole face

A grid has one direction for each of $d$ distinct [balanced primes](HelixCensus.md). Write $M=A+2B$ for its height and $D=A-B$ for its signed reading. Fix an opening height $M_0=2N>0$. Choose any subset $S$ of the directions. The face consists of all walks taking steps only in $S$, including the opening.

For each chosen direction $i$, write $M_i$ for the height after one step. The [rise identity](HelixInstant.lean) gives

$$
x_i=\frac{M_0}{M_i-M_0}.
$$

Here $x_i$ is one more than the exponent of that prime in the start. This identity holds even if the opening difference vanishes.

Now suppose the opening difference is nonzero. At any offset $j$ supported in $S$ we have

$$
 M_j=M_0\prod_{i\in S}\frac{x_i+j_i}{x_i},
 \qquad D_j=D_0\prod_{i\in S}\chi(x_i+j_i)\chi(x_i).
$$

The character $\chi$ takes values $0,1,-1$ on residues $0,1,2$ modulo three. Each $\chi(x_i)$ is its own inverse here. The formulas follow from the [shift identities](HelixAlong.lean), cancelling the unmoved factors. Recover the two counts as $A_j=(M_j+2D_j)/3$ and $B_j=(M_j-D_j)/3$.

[Lean proves](HelixVisibleFace.lean) that the opening pair and these $|S|$ single heights determine **all** readings on the face. The hypothesis matters. With zero opening difference an unseen residual sign can become visible on a later step.

## Counting what remains hidden

Write $N=3^k m$ with $3\nmid m$. For a visible grid the [ordered factors](HelixSlots.md) are $(c,b,x_1,\ldots,x_d)$ with product $m$. The opening determines $b=|D_0|/(2\cdot3^k)$. The one-step heights determine exactly the selected $x_i$. All remaining entries vary freely subject to one product. Thus the number of distinct full visible grids with exactly this face is

$$
\boxed{\displaystyle
 \tau_{d+1-|S|}\!\left(\frac{m}{b\prod_{i\in S}x_i}\right)}
$$

where $\tau_q(a)$ counts ordered factorizations of $a$ into $q$ positive integers, allowing ones. This counts grids once each even when multiple integers give the same grid.

In the example, $m=110$ and $b=5$. The first doubling gives $x_2=220/(240-220)=11$, with the subscript denoting the prime. The remaining product is $110/(5\cdot11)=2$. It can go into $c$, $x_3$ or $x_{29}$.

| Remaining factor 2 in | First doubling | First tripling | First step along 29 |
| --- | ---: | ---: | ---: |
| $c$ | 240 | 440 | 440 |
| $x_3$ | 240 | 330 | 440 |
| $x_{29}$ | 240 | 440 | 330 |

The table shows heights. Any further doubling leaves all three possibilities together.

[Free entries](HelixFreePart.lean) · [Index count](HelixSteps.lean) · [Exact count](HelixFaceCount.lean) · [Lean scope](../../../lean437/scopes/helix-faces-visible.json) · [Finite check](../prime-lists/helix_census.py) of 50,505 restrictions grouped into 20,421 classes.

[Can one ellipse count identify the whole grid?](HelixOneCount.md) With a finite list of candidates we can choose one location before observing the unknown grid.
