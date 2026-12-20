# Where doubling meets tripling

*Nick Scott · Research note · 19 December 2026*

Start at $468$ or $2124$. If I give you the counts after any number of doublings and, separately, the counts after any number of triplings, can you tell which start I chose?

| Start | At the start | After ×2 | After ×3 | After ×6 |
|---|---|---|---|---|
| $468=36\cdot13$ | (12, 12) | (16, 16) | (16, 16) | **(20, 22)** |
| $2124=36\cdot59$ | (12, 12) | (16, 16) | (16, 16) | **(24, 20)** |

The first three columns agree. So do the two separate walks all the way to infinity. At step $k\ge0$, either walk from either start gives $(4(k+3),4(k+3))$. One step in each direction breaks the tie. The signed differences are $-2$ and $4$.

The two starts also give the complete picture of the **angles**. Each supplies nine sites. Taken together, they fill all eighteen intersections of two families of circles. Every nonzero reading has one of those directions.

## What the single walk forgets

Use the [two ellipse counts](FullTurn.md) with all integer pairs and both signs,

$$
 A(n)=\#\{(x,y)\in\mathbb Z^2:x^2+xy+6y^2=n\},\qquad
 B(n)=\#\{(x,y)\in\mathbb Z^2:2x^2+xy+3y^2=n\}.
$$

Write $D=A-B$ and $M=A+2B$. For $q=2,3$ the three consecutive signed readings sum to zero and multiplying the level by $q^3$ restores $D$. At a level $m$ coprime to $6$,

$$
 D(2^i3^jm)=c_i c_jD(m),\quad
 M(2^i3^jm)=(i+1)(j+1)M(m),\quad
 (c_0,c_1,c_2)=(1,-1,0),\quad c_{i+3}=c_i .
$$

The first formula follows by applying the three-step rule in each direction, starting with $D(qm)=-D(m)$. The second is [the count formula](HelixCrossing.lean) `corner`. At $36m$ both exponents start at $2$. Along either axis one factor stays zero. Moving both exponents to $3$ restores the original difference.

The [finite count certificate](HelixCrossing.lean) gives $(A,B)(13)=(0,2)$ and $(A,B)(59)=(4,0)$, so the two masses agree at $4$. This proves the opening example. When $D(n)\ne0$ the mixed sample is already determined by

$$
 D(n)\,D(6n)=D(2n)\,D(3n).
$$

At $D(n)=0$ we lose the division step. The example realizes this ambiguity even with both infinite sequences of unsigned counts in hand. [The determinant proof](HelixTorus.lean) works with any balanced prime in the first direction and any multiplier coprime to it in the second.

## One quaternion, two angles

Set $(x,y,z,h)=(D(n),D(2n),D(3n),D(6n))$ and $s=\sqrt3$. Record the four components of a quaternion $Q=a+b\mathbf i+c\mathbf j+d\mathbf k$ as

$$
 (a,b,c,d)=(3x,s(x+2y),s(x+2z),x+2y+2z+4h).
$$

The real and first imaginary components give the [original axial trace](EllipseHelix.lean) up to a fixed rotation and scale. The real and second imaginary components do the same for tripling. At $36m$ the quaternion is $4D(m)\mathbf k$. All that survives is the mixed observation.

[Quaternion multiplication](HelixQuaternion.lean) gives

$$
 Q(2n)=\left(-\tfrac12-\tfrac{s}{2}\mathbf i\right)Q(n),\qquad
 Q(3n)=Q(n)\left(-\tfrac12-\tfrac{s}{2}\mathbf j\right).
$$

The two factors have order three. They fail to commute with each other, but acting on opposite sides makes the two operations commute by associativity. The order of multiplying the level by $2$ and $3$ therefore does not matter.

Take two complex readings

$$
 U=(a+d)+\mathrm i(b-c),\qquad V=(a-d)+\mathrm i(b+c).
$$

Sums and differences recover all four real components. The arithmetic enters in the next line,

$$
 |U|^2-|V|^2=4(ad-bc)=48(xh-yz)=0.
$$

Thus a nonzero reading gives two points on circles of the **same radius**. This is the condition that puts the normalized pair on a scaled Clifford torus. The two rotation rules alone allow different radii on a general quaternion.

Write $\lambda=(-1-\mathrm i\sqrt3)/2$. The [two motions](HelixTorus.lean) in these coordinates are

$$
 \begin{aligned}
  \times2 &: (U,V)\longmapsto(\lambda U,\lambda V),\\
  \times3 &: (U,V)\longmapsto(\bar\lambda U,\lambda V),\\
  \times6 &: (U,V)\longmapsto(U,\bar\lambda V).
 \end{aligned}
$$

One mixed step holds an entire complex coordinate still. Every step preserves both cubes. In fact, if $n=2^i3^jm$ with $6$ coprime to $m$, the [signed cube formula](HelixOrbit.lean) says

$$
 \boxed{U(n)^3=(4D(m))^3,\qquad V(n)^3=-(4D(m))^3.}
$$

Either cube by itself recovers $D(m)$ by taking a real cube root after the appropriate sign choice and dividing by four. Both phases together tell which step we are on modulo three in each direction. The size $4|D(m)|$ and mass $M(n)$ are kept separately when drawing the angles.

## Why there are eighteen crossings

For a nonzero reading normalize $(U,V)$ by their common positive radius to get $(Z,W)$. Starting at $2124$ gives $(1,-1)$. Starting at $468$ gives $(-1,1)$. After $i$ doublings and $j$ triplings the first start is at

$$
 N_{ij}=(\lambda^{i+2j},-\lambda^{i+j})
$$

and the second is at $-N_{ij}$. Let $C_k=-\lambda^{2k}$. The first family of circles has $W=C_jZ$ and the second has $W=C_i\bar Z$. At their intersection

$$
 C_j Z^2=C_i,\qquad |Z|=1 .
$$

The two solutions give exactly $N_{ij}$ and $-N_{ij}$. There are three choices of $C_i$ and three of $C_j$. Neither family crosses itself. Cubing $Z$ separates the two signs, and each ordered pair of phases fixes both indices modulo three. This gives [two disjoint sets of nine](HelixWeave.lean).

Why can't another integer add a nineteenth point? Strip the factors $2,3$ from the integer. At a remaining level $m$ the complex pair is $4D(m)(1,-\lambda^2)$. When $D(m)\ne0$ this is the direction of $N_{11}$ or its negative. Restoring the stripped factors just moves along the two circles. [The Lean classification](HelixComplete.lean) covers every integer with nonzero quaternion, including the count of the eighteen directions.

### Drawing the circles

Stereographic projection gives one way to see both angles in three dimensions. Set

$$
 r=\frac{1}{\sqrt2-\Re W},\qquad (X,Y,H)=r(\Re Z,\Im Z,\Im W).
$$

Then $X^2+Y^2=r^2$ and $(r-\sqrt2)^2+H^2=1$. The inverse is explicit. Read $r$ from the positive horizontal radius, then $Z=(X+\mathrm iY)/r$ and $W=\sqrt2-1/r+\mathrm iH/r$.

For $C=a+\mathrm ib$ of modulus one, the projection of $W=CZ$ satisfies

$$
 H=bX+aY,\qquad (X-a)^2+(Y+b)^2+H^2=2.
$$

The projection of $W=C\bar Z$ satisfies

$$
 H=bX-aY,\qquad (X-a)^2+(Y-b)^2+H^2=2.
$$

Each plane passes through the corresponding sphere center. The two paths are round circles of radius $\sqrt2$ in three dimensions. [The projection proof](HelixProjection.lean) checks the equations and injectivity. For the initial pair, $C=-1$ in both families. The planes are $H=-Y$ and $H=Y$. Their two crossings are $(-1\pm\sqrt2,0,0)$. Opposite points in four dimensions need not be opposite about the origin in this view.

These are [Villarceau circles](https://link.springer.com/article/10.1007/s00006-019-0960-5). The smooth interpolation is a drawing choice. The arithmetic selects individual crossings. The older helix still describes one angular walk with its height. The torus records two angles at once and omits the height.

## One more question

How long can an exact copy of the signed sequence hide? The two-step example has the answer

$$
 D(36t)=
 \begin{cases}D(t/6)&6\mid t,\\0&6\nmid t.\end{cases}
$$

So the readings along multiples of $36$ reproduce the entire sequence with five zeros inserted between successive terms. The [general copy theorem](HelixDelay.lean) replaces $6$ by the product $P$ of any list of independent balanced primes and $36$ by $P^2$. The number of directions and the length of the initial silence can both be arbitrarily large.

The next geometric question is what replaces the two circles when a third multiplier is allowed to vary independently.

## Reproduction

The [integer replay](../prime-lists/helix_torus.py) counts all lattice points through $2^{20}$. Of $174{,}762$ starting levels with the mixed term in range, $44{,}251$ give a nonzero quaternion. In $564$ cases only the mixed sample survives. The two reference orbits account for all eighteen observed directions. The script uses integer pairs for complex arithmetic in $\mathbb Z[\mathrm i\sqrt3]$.

The Lean 4.37 group is [`helix-torus`](../../../lean437/scopes/helix-torus.json). The finite scan and the general proofs are independent checks.
