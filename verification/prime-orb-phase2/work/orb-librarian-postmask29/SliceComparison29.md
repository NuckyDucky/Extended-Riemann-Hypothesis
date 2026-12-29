# A fixed-frame comparison without single-site separators

**Written argument and exact finite check.** At width 2 there are 249 independent binary legal columns. The fixed projection passes with a nonempty reflected set. Every whole-rank cover fails, even if the competitor can choose the frame size. Every single-site restriction spans its full four-dimensional space. Minimum separator support is seven. This example increases the projected rank from one to six and makes no short-list claim.

## Conventions

Use [CylinderRelation](../../../cylinder-crossing/CylinderRelation.lean#L25) coordinates $(a,b,c,d)$, so the target is $[a=c][b=d]$. All terms have $u=1,v=0,e=0$. A pair of four-vectors per site specifies its two face entries. The [top and bottom](../../../cylinder-channels/comparison/axis/collision/radix/phase/rooted/CylinderShop.lean#L22) are sums of two outer products, and the read is their product. Write $E_{ij}$ for a matrix unit and $J$ for the constant-one matrix. Every displayed factor uses zero and one only. Pad a single outer product with zeros.

## Construction

Use the 15 top matrices

* the nine $E_{ij}$ with $i,j>0$,
* $E_{i0}+E_{01}$ for $0\le i<4$,
* $E_{00}+E_{02}$ and $E_{00}+E_{10}+E_{03}$.

The last is $(e_0+e_1)e_0^T+e_0e_3^T$. These matrices form a basis of the hyperplane perpendicular to

\[
L=\begin{pmatrix}1&-1&-1&-2\\1&0&0&0\\1&0&0&0\\1&0&0&0\end{pmatrix}.
\]

Indeed the interior coordinates isolate nine coefficients. Coordinates 03 and 02 then isolate the last two, and column zero separates the remaining four. Use all products with the 16 bottom matrices $J$ and $E_{cd}$ for $(c,d)\ne(0,0)$, with zero second channel. These 240 terms form the ordinary set. The nine reflected terms have top $E_{00}$ and bottom $E_{cd}$ with $c,d>0$.

## What the frame saves

Use $m=1,d_0=c_0=0,x_0=e_0,b=1,h=42,n=0$. At the selected letters every reflected left and right channel vanishes by the bottom factors. Thus [Frame](../orb-phase2-29/PrimeOrbFrame29.lean#L39) holds, including its pivot. The [coefficient map](../orb-phase2-29/PrimeOrbStrips29.lean#L30) reads the zero column and zero row. Their common corner is repeated. The six independent axis matrices survive while all nine interior directions disappear. The second cost in [PostMask29.by_rank](OrbPostMask29.lean#L107) is $48(6+1)=336=42\cdot8$, giving the parameters for `Separates 45`. Even the first [Room](../orb-phase2-29/PrimeOrbTwo29.lean#L68) test costs $3\le4$. At this frame moving every term to ordinary raises the projected rank to seven and fails for every positive $h$.

In fact the complete set of tops spans all matrices because $E_{00}$ pairs nontrivially with $L$. For an all-ordinary frame of size $m$, the selected columns give $4m$ independent entries. On each of the other $4-m$ columns the independent frame vectors supply $m$ further independent readings, by triangularity. Thus projected rank plus $m^2$ equals $8m$, already too large. The use of a reflected set matters here.

## Every whole-rank cover

Consider only the 15 terms with bottom $J$. For any assignment, let $k$ of these belong to the reflected set. By [flip](../../../cylinder-channels/comparison/axis/collision/radix/phase/rooted/CylinderShop.lean#L43) and [Fibres.right](../orb-phase2-29/PrimeOrbFibres29.lean#L54), the right channel space contains every second-face vector of these terms at every letter. If that space has dimension at most $n$, the $k$ independent tops belong to a space of dimension at most $4n$. Hence the whole ordinary rank $s\ge15-k\ge15-4n$, including overlaps. This uses only one right letter.

For $m=1$, $s+2n+1\ge8$ using $n\le4$ or the trivial bound when $n>4$. For $m=2,3$, $s+n m(m+1)+m^2$ is at least 19 and 24 respectively. Each fails the strict requirement below $8m$. For $m=4$ the first Room inequality fails even at zero reflected rank. This excludes [Fibres.by_rank](../orb-phase2-29/PrimeOrbFibres29.lean#L64) for all its parameters. At fixed $m=1$ the second inequality alone excludes every whole-rank replacement, even with a supplied frame.

## Exact support and slices

The 16 bottoms form a basis, so the ordinary equations force each $(c,d)$-block of any annihilator to be a multiple of $L$. The reflected equations set that multiple to zero when $c,d>0$. The remaining seven disjoint blocks are free. A single nonzero block has seven entries, varying both $a$ and $b$. No nonzero annihilator can live on a single-site slice. The block $L$ at $(c,d)=(0,0)$ alone pairs to one with the target. In particular the frame has a strict advantage over the stated criteria, while direct separation remains possible.

## Reproduction

Run `python -I -B SliceComparison29.py` in this directory. The [checker](SliceComparison29.py) uses rational elimination on the actual face products. It verifies independence of 249 rows, projected ranks 6 and 7, all 256 full-rank single-site slices, and seven disjoint null blocks with the target pairings. It enumerates all 32,768 disjoint assignments on the 15 constant-bottom terms. Dropping shared ordinary copies and ignoring all other terms can only lower costs. The minimum second costs for $m=1,2,3,4$ were 9, 19, 24, 31. This is a finite calculation. No Lean replay of the application was performed.
