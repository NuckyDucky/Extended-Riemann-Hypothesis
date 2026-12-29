# Four width-one terms protect every pair

Take w=u=1, v=e=0. Use p=2a+b and q=2c+d in [CylinderRelation](../../../cylinder-crossing/CylinderRelation.lean#L25) order. The target is [p=q]. The [checker](FourSigned29.py) exports `tables[term][site][letter][slot]` with the unique vertical index 0. Each matrix has external letters as rows and horizontal indices as columns.

    J0 = [[1,0],[1,0]]    F = [[1,1],[1,0]]     G = [[1,1],[-1,-1]]
    H  = [[1,0],[1,1]]    Z = [[1,0],[0,0]]     O = [[0,0],[1,0]]

Use (J0,J0,J0,J0), (F,G,F,G), (H,H,F,G), (Z,Z,O,O) in original site order. Only the last term is reflected. These satisfy signed [Binary](../../../cylinder-channels/comparison/axis/collision/radix/square/AxisTables.lean#L169). Write J for the two-by-two ones matrix, M=(2,−2,1,−1) and N=(1,1,1,2)=J+E₁₁ in row-major order. The reads are

    1,   Mₚ M_q,   Nₚ M_q,   [p=0][q=3].

## Support

The first three reads alone distinguish every input. Dividing the second by the third gives Mₚ/Nₚ, respectively 2,−2,1,−1/2. Once p is known the third read determines M_q and hence q. The first read is constant one, so every pair of distinct read vectors is independent. This excludes all one- and two-point annihilators, including those off target, and implies every single-variable slice has rank two.

In (p,q) coordinates, +(1,1)+(2,1)−2(3,3) has read pairings 0, 4−2−2, −2−2+4, 0 and target pairing −1. This attains support three and maximum magnitude two. A nonzero ternary annihilator must have even support because its coefficients sum to zero. The mark +(0,0)+(0,1)−(1,2)−(1,3) kills all four terms by cancellation in each adjacent pair and hits the target with +1. Thus minimum support for either annihilation or separation is three over the integers and four for ternary marks. In particular direct Separates 0 holds.

## Rank criteria

The tops J,M,N,E₀₀ span all matrices. N−J supplies E₁₁ and M has unequal off-diagonal entries. With m=b=1, h=18, n=0, c₀=d₀=0 and x₀=(1,0), the [projection](../orb-phase2-29/PrimeOrbStrips29.lean#L30) reads column and row zero. N and J coincide there, giving rank two on the ordinary set and three after adding E₀₀. Both [reflected](../orb-phase2-29/PrimeOrbFibres29.lean#L50) channels vanish at the selected letters because the two O tables vanish at zero. The [frame](../orb-phase2-29/PrimeOrbFrame29.lean#L39) has unit pivot and bound two with vacuous triangular zeros. [PostMask29.by_rank](OrbPostMask29.lean#L107) accepts (18+1+5)(2+1)=18·4 and gives Separates 21. The first whole-rank Room test is not required here.

For any all-ordinary frame the m selected columns supply 2m independent readings. On each other column the m independent frame rows supply another m, by triangularity. The rank plus m² equals 4m for either m=1 or m=2, excluding the strict post-mask cost requirement even at n=0.

For [Fibres.by_rank](../orb-phase2-29/PrimeOrbFibres29.lean#L64), each third-site table has a nonzero slot at letter one. Thus every reflected second-face vector occurs up to sign in the common right space at one. If k terms are reflected, their independent tops force k≤2n. The whole ordinary rank bound s must satisfy s≥4−k even with overlaps. The second costs s+n·m(m+1)+m² are at least 5 and 8 respectively. Both violate the necessary strict bound below 4m for every b,h. This excludes every whole-rank cover, independent of the first inequality.

Run `python -I -B FourSigned29.py`. The rational check passed 64 read/flip comparisons, the projected and full ranks, all 120 pairs using only the first three terms, both marks and all 81 covers. Four terms are minimal for full top span with v=0. This is written and finite evidence, with no Lean replay or short-list claim.
