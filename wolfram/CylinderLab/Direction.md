# Which way does the eta product turn?

## Result and conventions

The prime address is given. The ordinary coefficient of $\eta(\tau)\eta(23\tau)$ distinguishes a fixed triangle, swap and turn. Here is a refinement that recovers **which of the two turns** in the December cylinder convention. It uses the separate summands of that coefficient. The scalar sum has erased their coordinates.

For each prime $p\ne23$, list the ordered pairs

$$x^2+23y^2=24p,\qquad x\equiv y\equiv-1\pmod6.$$

Euler's pentagonal expansion produces exactly these terms with weight $(-1)^{(x-y)/2}$ since $x=6a-1$, $y=6b-1$ and the parity equals $a+b$ modulo two. This sign is the eta sign. The cylinder coefficient is its negative after summing.

| Pairs | Move | Cylinder coefficient |
|---|---|---|
| none | swap B and C | 0 |
| two positive | identity, green | −2 |
| one negative | use $d=-x/y\bmod p$ in $[0,p)$, forward if $2d\le p$, reverse otherwise | +1 |

The ramified prime 23 is a separate identity of zero weight. At 2 and 3 direct enumeration gives $(5,-1),(-7,-1)$ respectively and $d=1,2$. The inequality includes equality at 2.

| p | (x,y) | d | move |
|---|---|---|---|
| 13 | (17,−1) | 4 | A to B |
| 29 | (11,5) | 21 | A to C |
| 59 | (29,5), (17,−7) | 6, 53 | identity |
| 829 | (−139,5), (137,−7) | 691, 138 | identity |

Thus 829 contributes two positive eta witnesses whose roots cancel modulo 829. The ordered triangle stays fixed during the step, and the **negative** score jump is $-2\log829$. The arrival is excluded at 829 and included at 830.

## Why the sign agrees with the cubic

This is a paper argument using the Hilbert class field and Artin reciprocity. It has not been formalized here. The classical input is the splitting field description in [Serre, §5.3](https://www.math.mcgill.ca/goren/SeminarOnCohomology/Serre.pdf#page=9). The earlier [project note](../../docs/proofs/cylinder-corner-interactions.md) gives the scalar convention and its references. No priority claim is intended.

Put $D=\sqrt{-23}$ and $\omega=(1+D)/2$. In $K=\mathbb Q(D)$ use $A=(2,\omega)$ and $B=(3,\omega)$. The norm of $\omega$ is six, so $(\omega)=AB$. The class group is cyclic of order three. Neither ideal is principal since $x^2+xy+6y^2$ never equals 2 or 3 at integer arguments (complete the square). Thus $[A]=[B]^{-1}$. The splitting field of $X^3-X-1$ is the Hilbert class field of $K$. We take Frobenius to act by raising residues to their norm power.

For $p>3$ unramified, $\alpha=(x+yD)/2=(x-y)/2+y\omega$ has norm $6p$. Modulo 3 the pair forces the factor $B$. Modulo 2 it selects $A$ for positive weight and $\bar A$ for negative weight. Write $P$ for the remaining norm-$p$ factor. The positive case requires $[P]=1$, and the negative case requires $[P]=[B]$ since $[\bar A B]=[B]^2$. Conversely those principal products have generators unique up to sign. Exact divisibility by one prime above 2 forces odd $x,y$ (even entries would give an element of $\mathbb Z[D]$ reducing identically at both primes above 2). Exact divisibility at $B$ gives $x=y\ne0\bmod3$. Exactly one sign then works modulo 6. An inert prime supplies no $P$. A principal split prime supplies both, while a nonprincipal split prime supplies just the one in the class of $B$. At $P$, $D=-x/y$ because $\alpha=0$ and $p\nmid y$.

It remains to **orient** the nonprincipal branch. Let $\sigma$ be arithmetic Frobenius at $B$, and order the cubic roots as $a,b=\sigma a,c=\sigma b$. Then
$$V=(a-b)(b-c)(c-a)=\sum_{\rm cyc}(ab^2-a^2b),\qquad V^2=-23.$$
At $B$, $V$ reduces to $T_7-T_5=7-5=2\bmod3$ where $T_j$ is the sum of the roots to the $j$th power. Also $D=-1\bmod B$. Consequently $V=D$ in the field, since the two global choices have distinct reductions. At every $P$ in the same ideal class, reciprocity gives the **same** $\sigma$, and $V$ reduces to $T_{2p+1}-T_{p+2}$. This is precisely the direction tag of the original widget. Choosing a different labeling convention can reverse the displayed directions.

## Higher powers

Replace $p$ by $p^r$ with $p>3$, $p\ne23$, and retain **primitive** pairs only, $\gcd(x,y)=1$. This discards simultaneous factors $P\bar P$. The residual ideal must be $P^r$, so the same argument reads its class. The root is now $-x/y$ modulo $p^r$, reducing to the chosen branch modulo $p$. For a turn, let $d_r$ lift its original $d$ by Hensel's lemma. At exponents $1,2,0\bmod3$ we obtain respectively one negative pair at $d_r$, one negative pair at $-d_r$, or both positive pairs at $\pm d_r$. A fixed prime always gives both. An inert prime never gives primitive pairs. In particular **do not** apply the smaller-root rule anew at each power to choose the permutation, since the size ordering of a lifted residue can change. This primitive calculation concerns branches. The full Euler coefficient and the trace of a power have their own multiplicities.

At 13 the residues at the second through sixth powers are 22, {360,1837}, 8428, 191499, {1293673,3533136}. See powers.json for all branch totals and the independent lifts. The script powers.py checks 858 powers with $r\ge2$ below $2^{25}$.

## Implementation checks

DirectedEta.wl can supply the seven fields of a prime row to the unmodified native kernel. Replay.wls locally blocks the cubic lookup while testing the two clocks, then compares all prime rows separately. It ran in Wolfram 15 with all 270 fixtures, maximum absolute discrepancy $5.69\cdot10^{-14}$ or less, and no messages. In the large scan spectrum.cpp checks each pair by cross-multiplication against an independent Frobenius computation. At fixed primes it also checks opposition of the two roots. The scan operates on a single CPU thread with a segmented sieve. Each finished file wordK.txt spans $[2^K,2^{K+1})$. Integer arithmetic is used for these comparisons. Floating-point logs enter only the spectral and score measurements.
