# Forty-two independent binary terms

Minimum separator support is **seven over the integers** and **eight with ternary coefficients**. The fixed projected criterion passes with a nonempty reflected set. Every whole-rank cover fails.

## Reusable raw tables

Run `python -I -B ReducedSlice29.py` here. To get the exact witness in Python use `from ReducedSlice29 import raw_tables` and `terms = raw_tables()`. The function returns 42 tuples, each containing four pairs of masks in original site order a,b,c,d. Set w=2, u=1, v=0, e=0. Identify Label 2 with 0,1,2,3, Label 1 with 0,1 and Label 0 with 0, using the same bijection at all sites. For zero-based term z and site s, the table entry at label x and indices i,0 is

    (terms[z][s][i] >> x) & 1

Use S=0 through 40 and T={41}. No pre-flipping. Each entry meets [Binary](../../../cylinder-channels/comparison/axis/collision/radix/square/AxisTables.lean#L169). Write a read as top at p=(a,b) times bottom at q=(c,d), and J for the ones matrix.

* 0–14 use the original fifteen tops with bottom J. These are Eᵢⱼ for i,j>0, Eᵢ₀+E₀₁ for i=0,1,2,3, then E₀₀+E₀₂ and E₀₀+E₁₀+E₀₃. The last uses (e₀+e₁)e₀ᵀ+e₀e₃ᵀ. Their span is perpendicular to L with first row (1,−1,−1,−2) and three further rows (1,0,0,0). The nine interior coordinates, then 03 and 02, then column zero establish independence. J lies in this span.
* 15–24 use J on top and the ten nonconstant squarefree monomials of degree at most two in the four address bits of (c,d) below. Each monomial factors across c,d. These tests distinguish a swap when c≠d.
* 25–40 use all products of four top tests with the four linear bottom bits. In the shorthand (f,g,F,G) for fgᵀ+FGᵀ, where each number is a support mask, the top tests are (3,11,4,3), (3,7,4,12), (3,13,8,3), (1,10,14,5). Each consists of two disjoint rectangles, pairs to zero with L and together they label the sixteen positions with distinct four-bit addresses.
* 41 uses E₀₀ times E₁₁.

## Exact sparse-support certificate

Write an annihilator as a 16×16 integer matrix Z. The first family forces its row sums into span(L). A nonzero multiple has support seven and absolute sum at least eight, since L contains a unit entry. Thus the row sums vanish for support ≤6, and also for ternary support ≤7.

The column sums annihilate all degree ≤2 Boolean monomials, including the constant from J times J. A nonzero integer vector doing so has support at least eight. Divide by the gcd and reduce modulo two. The eleven monomials are independent over the two-element field by evaluation on addresses of weights zero through two. Their five-dimensional orthogonal complement equals the affine functions, since every monomial of degree at most three has even sum. Every nonzero affine function has weight eight or sixteen. Thus the column sums vanish in both small-support cases.

Each active row and column now contains at least two entries, leaving at most three of each. Let P and Q be the address matrices on these active rows and columns, each prefixed by a ones column. The mixed tests and zero margins give Pᵀ Z Q=0 on this restriction. Both address matrices have full row rank over the rationals. A coordinate separating two cube vertices forces the affine parameter of any third binary point on their line to be zero or one. Apply a left inverse of Pᵀ on the left and a right inverse of Q on the right. This gives Z=0.

For support seven, put L at q=(0,0) alone. It kills all ordinary terms by orthogonality and the reflected term by its bottom, pairing to one with [the target](../../../cylinder-crossing/CylinderRelation.lean#L25). Its height is two. For ternary support eight use only p=(0,0) with c even, taking the sign (−1) to the power c/2 plus the population count of d. This alternates over three free bits, so all degree ≤2 bottom tests vanish in the sum. The reflected bottom is absent since c≠1. Only q=(0,0) contributes to the target, with value one. This proves direct Separates 0.

## Rank comparison

Take m=b=1, h=42, n=0, c₀=d₀=0, x₀=e₀. In [Fibres](../orb-phase2-29/PrimeOrbFibres29.lean#L50) channel (i,j) reads kᵢ(d)fⱼ(a) and gⱼ(b)hᵢ(c) for site arrays f,g,h,k. Both vanish at the selected letters for term 41. The [frame](../orb-phase2-29/PrimeOrbFrame29.lean#L39) has unit pivot, height ≤4, vacuous triangular zeros and zero kill sums. The chosen letter map is injective. [Projection](../orb-phase2-29/PrimeOrbStrips29.lean#L30) reads row and column zero with their corner repeated. The ordinary tops span L-perp, giving projected rank six. Including E₀₀ raises it to seven. [PostMask29.by_rank](OrbPostMask29.lean#L107) has cost 48·7=42·8 giving Separates 45. All-ordinary fails at every frame because the full top basis gives rank 4m+(4−m)m by triangular pivots, already 8m after adding m².

For [Fibres.by_rank](../orb-phase2-29/PrimeOrbFibres29.lean#L64), restrict to terms 0–14 and 41. These sixteen independent tops all have a nonzero third-face slot at letter one. Hence k reflected terms among them expose their second-face vectors in a common space of dimension ≤n, putting the tops in a space of dimension ≤4n. Thus k≤4n and s≥16−k even with overlaps. For m=1,2,3,4 minimizing s+n·m(m+1)+m² gives 9,20,25,32. All-reflected and all-ordinary attain the relevant extrema before Room. Each minimum is at least 8m, excluding the second Room inequality for every positive h and allowed b.

The checker passed 42 independent reads, 10,752 read/flip comparisons, both address bijections, 26,332 bottom subsets of size one through seven, 256 full single-variable slices, both witnesses, projected ranks 6/7 and 65,536 cover restrictions. This is written and exact finite evidence about the displayed factorizations. No minimum-list-size, short-list or Lean replay claim is made.
