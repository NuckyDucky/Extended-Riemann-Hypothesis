# Four zero-one tables force the reflected choice

Width one, u=1, v=e=0. In [the original order](../../../cylinder-crossing/CylinderRelation.lean#L25) put p=2a+b and q=2c+d. The target is [p=q]. [FourUnsigned29.py](FourUnsigned29.py) exports raw_tables(). Site s of term z has value (terms[z][s][i] >> x) & 1 at physical letter x, horizontal index i and vertical index zero. The raw site pairs below are masks for indices 0 and 1.

| Term | First site | Second | Third | Fourth | Read |
| --- | --- | --- | --- | --- | --- |
| 0 | 3,0 | 3,0 | 3,0 | 3,0 | 1 |
| 1 | 1,3 | 3,2 | 2,3 | 2,3 | U(p)V(q) |
| 2 | 2,3 | 2,3 | 1,3 | 3,2 | V(p)U(q) |
| 3 | 1,0 | 1,0 | 2,0 | 2,0 | [p=0][q=3] |

The row-major top and bottom factors are J=(1,1,1,1), U=(1,2,0,1), V=(1,1,1,2) and matrix units as indicated. Each is a sum of at most two zero-one rectangles. This supplies the [binary condition](../../../cylinder-channels/comparison/axis/collision/radix/square/AxisTables.lean#L169) even with unsigned entries.

## Support and slices

The four ratios U/V are 1, 2, 0 and 1/2. The second and third reads agree exactly on the target. The constant read forces a two-entry annihilator to subtract equal readings, hence its target pairing vanishes. Four pairs of equal records survive, each with equal target values. Changing any one physical bit changes U, and V stays positive. The second read detects any such change to p, the third any such change to q. Together with the constant read this proves full rank on all 32 one-site slices.

At q=0 use coefficients (−2,1,1,0) on p. These annihilate every read and pair to −2 with the target. Thus minimum separator support is three over the integers, rationals and reals. A ternary annihilator must have even support by the constant read. The alternating square +00−01−10+11 in (p,q) kills the reads and hits twice. Its coefficients have absolute value one, so this gives Separates 0 directly and minimum ternary separator support four. The [signed example](FourSigned29.md) further rules out all two-entry annihilators.

## Unique choice of split, letters and pivot direction

Use [PostMask29.by_rank](OrbPostMask29.lean#L107). Take S={0,1,2}, T={3}, m=1, c=d=0, x=e₀. Every reflected channel vanishes at the selected letters. The [frame](../orb-phase2-29/PrimeOrbFrame29.lean#L39) has a unit pivot. The [projection](../orb-phase2-29/PrimeOrbStrips29.lean#L30) reads column and row zero, repeating the corner. J and U are independent there and V agrees with J. Thus the projected rank is two, while the same three whole tops have rank three.

With b=2 and h=21 both original [box inequalities](../orb-phase2-29/PrimeOrbTwo29.lean#L68) using the projected rank are equalities. They read 4=4 and 28·3=21·4. The result via this criterion is Separates 25. Using the supplied frame alone permits b=0 and h=15 giving Separates 17.

Here is why every successful use of that criterion with these factorizations forces this split and direction.

1. If S contains all four terms, the four tops span the full two-by-two space. When m=1 the selected column gives two coordinates and the nonzero frame vector gives an independent third from the other column. When m=2 both columns are read. Adding m² already costs 4m. The criterion requires strictly less than 4m because h+b+5>h.
2. At m=2 any reflected term has some nonzero left channel on the two selected letters. This gives n≥1 so the cost is at least 6+4. Thus only m=1 remains.
3. At m=1 retain just column d of each ordinary top and add twice the larger of the two selected reflected ranks, plus one. The exact check over 81 covers and four ordered pivot choices leaves six possibilities with cost below four. Removing those with S full leaves only the displayed split and letters. This calculation depends only on the masks, so it places no bound on the quantified frame coordinates.
4. At this choice J and U span the selected column. V−J=E₁₁ is zero there, yet contributes a new reading x₁ if x₁≠0. Hence x₁=0, with x₀ nonzero by pivot. Conversely these directions work subject to the height bound and h≥3(b+5), with n=0.

The competing [Fibres.by_rank](../orb-phase2-29/PrimeOrbFibres29.lean#L64) checks every right letter. At letter one the third face of every term has a nonzero slot. Hence k reflected terms expose all their second-face vectors there, so their independent tops give k≤2n. The whole ordinary rank is at least 4−k, including overlaps. The minimum costs before height factors are 5 and 8 at m=1 and m=2, respectively, attained by all ordinary. Both fail.

Run `python -I -B FourUnsigned29.py`. It checks all 64 reads against both factorizations, all 120 pairs, every cover including overlaps, both witnesses and the required ranks by rational elimination. This is a written proof with exact finite checks. The uniqueness assertion concerns this criterion, these specific raw factors and the stated orientation. It leaves other factorizations and the general short-list problem open.
