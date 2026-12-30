# Sixteen terms suffice for the fixed-frame comparison

Use [the same coordinates and frame](SliceComparison29.md) at w=2, u=1, v=0, e=0. Write J for the four-by-four ones matrix and Eᵢⱼ for a matrix unit. Each term reads a top on (a,b) times a bottom on (c,d).

* Six axis tops with bottom J are Eᵢ₀+E₀₁ for i=0,1,2,3, then E₀₀+E₀₂ and E₀₀+E₁₀+E₀₃.
* For cyclic triples (i,j,k)=(1,2,3),(2,3,1),(3,1,2), use two tops with bottom J, namely 2Eᵢᵢ+Eᵢⱼ and Eᵢₖ.
* For each i=1,2,3 add top J+Eᵢᵢ and bottom [c≠i]+[d≠i].
* The only reflected term is E₀₀ times E₁₁.

Every matrix is the sum of at most two outer products of zero-one vectors. In particular 2Eᵢᵢ+Eᵢⱼ uses eᵢ(eᵢ+eⱼ)ᵀ and eᵢeᵢᵀ. The two bottom indicators use one constant vector each. The final axis top uses (e₀+e₁)e₀ᵀ and e₀e₃ᵀ. [Binary](../../../cylinder-channels/comparison/axis/collision/radix/square/AxisTables.lean#L169) tests individual entries before contraction.

## Independence and slices

On the interior 3×3 coordinates the six sparse interior tops are independent. The three functionals Mᵢᵢ−2Mᵢⱼ kill those six and read the three dense tops as the columns of I−J of size three, which is invertible over ℚ. The six axis tops are independent by coordinates 03, 02 and column zero. The original L annihilates all fifteen, including J+Eᵢᵢ, and pairs to one with E₀₀. Thus the sixteen tops form a basis. Nonzero bottoms give independent reads by dual evaluation on the tops.

Varying a or b at fixed c,d always leaves at least two dense tops active, since only c=d=i suppresses the i-th. Column or row zero already spans from the axis tops. Each nonzero column i has all four unit directions from the axes and sparse interior tops. In row i>0 these supply e₀, 2eᵢ+eⱼ and eₖ. A surviving dense top indexed differently from i supplies the ones vector, completing that row. Every (a,b) is covered by a constant-bottom term. Varying c or d therefore supplies the ones direction and, from the three dense terms, each eᵢ modulo that direction. All 256 single-variable slices span dimension four.

## Criteria

The fifteen ordinary tops have rank six on the selected row and column zero because they lie in L-perp and the six axes survive. The extra top increases this to seven. At d₀=c₀=0 the reflected bottom E₁₁ kills both reflected channel families. Taking x₀=e₀, m=b=1, n=0, h=42 gives 48·7=42·8 in [PostMask29.by_rank](OrbPostMask29.lean#L107), hence Separates 45. With all terms ordinary any frame costs 8m before height factors by the full top basis and triangular pivots.

At right letter **one**, every third face has a nonzero slot. Hence [Fibres.by_rank](../orb-phase2-29/PrimeOrbFibres29.lean#L64) exposes every reflected second-face vector at a common letter. If k terms are reflected their independent tops force k≤4n, and s≥16−k even with overlaps. Minimizing s+n·m(m+1)+m² gives 9,20,25,32 for m=1,2,3,4, respectively, all at least 8m. The all-reflected and all-ordinary assignments attain the rank-cost endpoints before imposing Room. Positive h and b force strict cost below 8m. This excludes all whole-rank covers.

**Support changes.** Every bottom is symmetric. The difference of point masses at (0,1,0,1) and (0,1,1,0) annihilates the reads and pairs to one with the target. No point alone works by full slices. Thus minimum support is exactly two, and Separates 0 already holds directly. The seven-entry minimum of the large example is lost. This is a criterion comparison at fixed width, with no short-list or global minimality claim. Sixteen is minimal if one also requires a full sixteen-dimensional top span with v=0.

Run `python -I -B CompactSlice29.py`. The rational checker passed the ranks, all read/flip identities, 256 slices and 65,536 disjoint assignments. Removing overlaps only decreases ordinary cost. This is written and finite evidence without a Lean replay.
