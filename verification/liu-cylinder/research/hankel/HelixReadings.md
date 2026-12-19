# When every measured color is zero

*Nick Scott · 19 December 2026*

I can pick the next corner of the prime cylinder from a triangle with three silent vertices. The two original starts agree at every vertex. The signed area tells me **where to look next**.

[Explore the triangle](../../../../site/widgets/helix-triangle/index.html) · [Lean files](../../../lean437/scopes/helix-readings.json) · [Integer checks](../prime-lists/helix_readings.py)

## The measurement

Let $A(n)$ and $B(n)$ count all integer points on the respective shells

$$
x^2+xy+6y^2=n,\qquad 2x^2+xy+3y^2=n.
$$

I call $M=A+2B$ the height and $D=A-B$ the signed color. Take the directions $2,3,29$. Start at $n=393588=13\cdot174^2$ or $n=1786284=59\cdot174^2$. These [counts](HelixWitness.lean) include both signs.

| Multiplier | First pair | Second pair | Height | Signed color |
|---:|---:|---:|---:|---:|
| 1 | (36, 36) | (36, 36) | 108 | 0 |
| 24 | (96, 96) | (96, 96) | 288 | 0 |
| 58 | (64, 64) | (64, 64) | 192 | 0 |
| 174 | (84, 86) | (88, 84) | 256 | $-2$ or $4$ |

Use the multiplier as the horizontal coordinate. Close the first three points by a chord. The negative of twice their signed area is

$$
C=57(288-108)-23(192-108)=8328.
$$

The [quaternion paint](HelixCube.lean) reads this integer directly. The $i$ component of the stored second-order coefficient is four times the signed area. Multiplying that component by $-1/2$ gives $C$. Distinguish this area from the color $D$ at a vertex and from the optimal constant $C(T)$ in the correlation question.

## Why 8328 selects 174

Write $n=2^{x-1}3^{y-1}29^{z-1}m$ with none of these primes dividing $m$. A positive shell pairs each lattice point with its opposite. Thus $M(m)=2u$ for an integer $u$. Conversely, [every positive even mass occurs](HelixProfiles.lean) away from the axes. A fresh balanced prime $q$ gives $M(q^{u-1})=2u$.

At height $108$ the possibilities are exactly the **80** ordered positive factorizations $xyzu=54$. At $24=2^3\cdot3$ and $58=2\cdot29$ the heights are

$$
Y=2u(x+3)(y+1)z,\qquad Z=2u(x+1)y(z+1).
$$

The first height takes 22 values across the 80 rows. The second takes 15. The integer $57(Y-108)-23(Z-108)$ takes **80 distinct values**. [Lean checks the finite table](HelixProfiles.lean) and [connects it to every positive start of height 108](HelixCube.lean). In particular $8328$ selects $(x,y,z,u)=(3,3,3,2)$.

All three exponents are $2$. Each contributes a zero to the product for $D$ until I turn it. One simultaneous step multiplies the start by $2\cdot3\cdot29=174$. The signed answer there supplies the remaining information. The area determines the profile. Both starts share it.

There is a second shortcut for this particular row. In any dimension, two successive diagonal heights $2^r3^d$ and $2^r4^d$ force every exponent to be $2$. [The proof](HelixDiagonal.lean) uses neighboring divisors and the residues of powers of three modulo eight.

## How short can the triangle be?

Fix $M(n)=108$ and allow two further visits of the form $2^a3^b29^c$ with nonnegative exponents. The goal here is to identify the **height profile**. The cost is the larger multiplier, measured from the start.

**The minimum is 58.** [The lower bound](HelixBudget.lean) permits the second multiplier to depend on the exact first height. For each first choice below 58 I give a possible answer. Whatever the next choice below 58, two positive starts give those same answers and different profiles. The upper bound uses the fixed pair $24,58$. Even its signed area suffices.

An [exhaustive calculation](../prime-lists/helix_readings.py) compares three restrictions on the same 80 rows. The last two optima below are computational results.

| Measurements after the initial height | First separating choice | Largest multiplier used |
|---|---|---:|
| Area across different directions | $1,24,58$ or $1,48,58$ | 58 |
| Area on one repeated step | $1,K,K^2$ with $K=75168$ | 5,650,228,224 |
| One further height | $2^{13}3^{10}29$ | 14,028,152,832 |

The two triangles each require two later heights. The single-height row spends one fewer observation. Fixing the directions of travel changes the cost substantially.

For any repeated step, write $H,Y,Z$ for the heights and $K>1$ for the multiplier. Then $C=(K-1)(K(Y-H)-(Z-Y))$. Knowing $H,C$ fixes $(K+1)Y-Z$. Therefore $Z$ is fixed modulo $K+1$. Any known interval of $K+1$ consecutive integers containing $Z$ recovers both heights exactly. [The general bound](HelixTriangle.lean) gives $Z\le H\prod_i(1+2k_i)$ for step exponents $k_i$.

## What survives in every dimension

For a list of $d$ [independent balanced primes](EllipseTower.lean), consider an unknown integer start. One scalar question gives $M$ or $D$ at any nonnegative offset. The next question may depend on the preceding answers. The aim is to predict both counts everywhere.

* With one or more axes, **three scalar questions suffice and two can fail**. With one axis, [two adjacent full pairs suffice](HelixSingle.lean).
* With at least two axes, [even two full pairs can fail](HelixMinimum.lean). I fix a possible first answer before the observer chooses the next offset. One axis makes the first color zero and a second axis makes the second color zero. A compensating change of exponents keeps the promised first height fixed.

For the upper bound put $H=M(n)$, $b=H+1$ and $t=3b^d$. Index the axes from zero. Ask for a second height $Y$ at offset $k_i=t b^i$. The signed color returns unchanged there. The [integer product expansion](HelixDigits.lean) gives

$$
\frac{Y-H}{t}=\sum_{i=0}^{d-1} b^i r_i+b^d w,\qquad
r_i=M(p_i n)-H,\qquad 0\le r_i\le H,\qquad w\in\mathbb Z.
$$

The low digits give all rises. At a nonzero start with positive height the exponents are $e_i=H/r_i-1$. Step on precisely the axes with $e_i\equiv2\pmod3$ and ask for $D$ there. [The reconstruction](HelixReading.lean) covers zero height, the origin and the empty list as well. At zero height the digit formula simply returns zeros.

This bound counts exact scalar questions. The offsets and the size of each answer can be enormous. The [area version](HelixArea.lean) chooses a prime-power base above $H$ and reads the same digits from the signed triangle on $1,K,K^2$. Its two later vertices cost two raw heights.

[How far must we go to see every color?](HelixColors.md) gives the sharp cutoff for the whole grid and explains the last unresolved pair at height 108. These are reconstruction statements. The uniform estimate for [signed prime sums](TurnStack.md) remains open.
