# The last color at 174

The [triangle](HelixReadings.md) detects **80 height profiles**. Restoring the signed difference gives **140 complete grids**, with just one pair still tied after the visits at 6, 58 and 87. The first multiplier that breaks that tie is 174.

| Start $n$ | $n$ | $6n$ | $58n$ | $87n$ | $174n$ |
| --- | --- | --- | --- | --- | --- |
| $13\cdot174^2$ | (36, 36) | (64, 64) | (64, 64) | (64, 64) | (84, 86) |
| $59\cdot174^2$ | (36, 36) | (64, 64) | (64, 64) | (64, 64) | (88, 84) |

Each pair counts **all** integer solutions of $A=x^2+xy+6y^2$ and $B=2x^2+xy+3y^2$ at the given level. Write $M=A(n)+2B(n)$ and $D=A(n)-B(n)$ for the height and signed difference of these counts. At the final visit both heights are 256. Their differences are $-2$ and $4$. The [interactive triangle](../../../../site/widgets/helix-triangle/index.html) starts with the same two examples.

## Why this is the first place

Strip the primes in a [list of independent balanced directions](EllipseTower.lean) from a positive start. Call the remaining integer $m$ and the exponents $e_i$. A reading at offset $k$ means multiplying the start by $\prod_i p_i^{k_i}$. Put $\chi(t)=0,1,-1$ according as $t$ is $0,1,2$ modulo three. The channels at that offset are

$$
M_k=M(m)\prod_i(e_i+1+k_i),\qquad
D_k=D(m)\prod_i\chi(e_i+1+k_i).
$$

For equal exponents and residual heights but different residual signs or amplitudes, a visit distinguishes the starts exactly when every color factor is nonzero. [First visibility](HelixVisibility.lean) gives the smallest distinguishing multiplier,

$$
K(e)=\prod_{i:\ e_i\equiv2\bmod3} p_i .
$$

It divides every distinguishing multiplier. Some multiples can mask the difference again. In the table all three exponents are two, so a successful visit requires each offset to be nonzero modulo three. The product $2\cdot3\cdot29=174$ is the first one.

[For any such prime list](HelixCutoff.lean), readings through $\prod_i p_i$ determine the entire grid. The initial height and the one-step rises recover the exponents when the height is positive. One more visit reveals the residual color. The zero-height case is constant. Conversely, there are two positive starts of height $4\cdot3^d$ that agree at **every smaller multiplier**. This is a sharp cutoff even with arbitrarily many visits. [The three-axis specialization](HelixFirst.lean) uses the two starts above.

## Why there are 140 patterns

Fix $M=108$ and the axes $2,3,29$. Put $(x,y,z)=(e_1+1,e_2+1,e_3+1)$ and $u=M(m)/2$. The 80 solutions of $xyzu=54$ determine the height grid. [The arithmetic classification](HelixShape.lean) and [its converse](HelixRealize.lean) identify the possible residual colors exactly,

$$
D(m)\in\{2b\chi(c): b,c>0,\ bc=u\}.
$$

For each factorization, $m=59^{b-1}13^{c-1}$ realizes the color away from the three axes. For example $u=6$ gives $-6,0,12$. Different factorizations that give zero count once. [Lean enumerates the states](HelixPalette.lean) and [proves that they describe exactly 140 distinct functions](HelixAtlas.lean) on the whole nonnegative octant. This includes a proof that every state occurs at a positive integer.

[Three fixed visits](HelixFour.lean) at 6, 58 and 87 give 139 distinct triples. The only collision is the table above. Adding 174 resolves it.

[The general fixed schedule](HelixCensus.md) recovers every grid at height $4\cdot3^k$ with $d+1$ predetermined paired readings. When $k\ge d$, this number is minimal at the product cutoff. [The three signs](HelixColorPi.md) give the exact number of positive, neutral and negative grids.

## An independent finite check

Run `python -B verification/liu-cylinder/research/prime-lists/helix_colors.py` from the checkout root. The [script](../prime-lists/helix_colors.py) checks the formula against direct lattice counts at the 29 permitted multipliers for each of 800 small starts and both witnesses. Separately, it searches the 140 patterns.

* Exactly 40 of the patterns have residual color zero. The two counts agree at every offset in just these patterns.
* With all visits fixed in advance and the multiplier capped at 174, the search finds exactly three winning sets of size four. Each contains 58, 87 and 174, with the remaining visit at 6, 48 or 162.
* If visits can depend on earlier answers, heights at 24 and 58 identify the row. Read the difference at $K(e)$ to finish. The search excludes two adaptive visits within the cap even when both original counts are known.

The search statements concern this finite experiment. The [Lean scope](../../../lean437/scopes/helix-colors.json) proves the arithmetic classification, the sharp multiplier cutoff and the four specified visits. Neither the cutoff nor a count of distinguishable grids estimates the signed prime sums in the [full-turn question](TurnStack.md).
