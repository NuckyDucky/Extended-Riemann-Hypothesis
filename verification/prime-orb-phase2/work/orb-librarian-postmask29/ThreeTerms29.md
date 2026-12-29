# Width one, three signed binary terms

Three terms suffice for **target separator** support three and ternary separator support four. Requiring support three for **all annihilators** is stronger and impossible with three terms and a nonempty reflected set vanishing on both pivot channels.

## Tables

Use [CylinderRelation](../../../cylinder-crossing/CylinderRelation.lean#L25) order (a,b,c,d). Write p=2a+b, q=2c+d. All terms have w=u=1 and v=e=0. The [checker](ThreeTerms29.py) exports `tables[term][site][letter][slot]` at vertical index zero. The matrices below have rows indexed by the external bit, columns by the horizontal bit.

    J0 = [[1,0],[1,0]]     F = [[1,1],[1,0]]     G = [[1,1],[-1,-1]]
    Z  = [[1,0],[0,0]]     O = [[0,0],[1,0]]

Take (J0,J0,J0,J0), (F,G,F,G), (Z,Z,O,O). This uses signed [Binary](../../../cylinder-channels/comparison/axis/collision/radix/square/AxisTables.lean#L169). The three reads are 1, MₚM_q and [p=0][q=3], where M=(2,−2,1,−1). Interchanging one bit changes M and the other factor never vanishes. With the constant read this gives full rank on every one-variable slice.

## Exact support

On the target diagonal the second read is 4 or 1. Off it the values are −4,−2,−1,2. The constant read forces a two-point annihilator to be a scaled difference. Equal second reads have equal target values, ruling out such a separator. The mark +(0,0)+(1,2)−2(2,2), in (p,q) coordinates, has second pairing 4−2−2=0 and target pairing −1. For ternary marks the constant read forces even support. The mark +(0,0)+(0,1)−(0,2)−(1,2) has second pairing 4−4−2+2=0 and target pairing 1. Both avoid (0,3). The latter gives Separates 0. The off-target difference (0,1)−(1,0) is a two-point annihilator.

## Frame and cover comparison

Take S={0,1}, T={2}, m=b=1, n=0, h=18, d₀=c₀=0, x₀=(1,0). Reflection gives left Kᵢ(d)Fⱼ(a), right Gⱼ(b)Hᵢ(c) for the four respective site tables F,G,H,K. Both channels vanish at the chosen letters for term 2. The frame has unit pivot and bound two, with the ordered condition vacuous. [Projection](../orb-phase2-29/PrimeOrbStrips29.lean#L30) reads column and row zero. The ordinary rank is two, rising to three if the last term joins at this frame. [PostMask29.by_rank](OrbPostMask29.lean#L107) accepts 24·3=18·4, giving Separates 21. Its statement does not require the first Room inequality.

For [Fibres.by_rank](../orb-phase2-29/PrimeOrbFibres29.lean#L64) the first Room inequality forces (n+1)m<2, hence m=1,n=0. Every term has some nonzero right channel at some letter, so T must be empty. All three tops are independent. The second Room test would require 3+1<4. This covers overlaps and all b,h. Even dropping the first test at m=1 does not help. With n=1, cost below four forces s=0, putting all terms in T. At c=0 the first two right families span (1,1) and (1,−1). With n≥2 the cost is already too large. Two terms with v=0 cannot have this whole-rank obstruction since all ordinary then have s≤2, and m=1,n=0,b=2,h=21 passes both tests.

This is a fixed-frame comparison. At m=2 an all-ordinary **post-mask** rank three costs 3+4<8 and can pass for large h, unlike whole-rank Room. No short-list or all-frame advantage is asserted.

## Stronger obstruction

For arbitrary single pivot letters, a term whose reflected left and right channels both vanish there reads zero whenever d or c respectively is the chosen letter. This leaves twelve input positions on which at most two other reads are active. At width one each legal read factors across either (a,b)|(c,d) or (a,d)|(c,b), with each factor a sum of at most two products of signed binary entries. If a read is zero at one of the twelve positions, its zero factor vanishes on four positions, at least two among the twelve. Those two read vectors lie on one coordinate axis and admit a nonzero annihilator of support at most two. If neither remaining read has a zero, the entries have magnitudes 1,2,4. Their ratios have just ten possibilities ±2^j for −2≤j≤2. Two of the twelve vectors are proportional. This argument covers both orientations and the zero-width split, with no restriction on the frame vector. It does not force nonzero target pairing.

## Evidence

Run `python -I -B ThreeTerms29.py`. The rational check passed 32 slices, all 120 position pairs, both witnesses, the flip identities, and 27 covers including overlaps at each of two letters. The minimum m=1 second cost was four. Night and the HIGH orb-width matrix supplied context. [GridValidation](GridValidation.md) addresses different, larger grids and [Review](../orb-phase2-29/simultaneous/toom/Review.md) treats a single width-one term. This is a written and finite check without Lean replay.
