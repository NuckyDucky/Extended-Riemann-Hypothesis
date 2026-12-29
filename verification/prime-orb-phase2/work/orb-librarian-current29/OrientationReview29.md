# Orientation review

Manual comparison of [Oriented](../orb-phase2-29/Oriented.md), [GraphRank](../orb-phase2-29/GraphRank.md), [OrientedSmall29](OrientedSmall29.md) and [UncrossSmall29](UncrossSmall29.md). No enumeration rerun or Lean check.

## Signs and quantifiers

Use net **outflow** z. The cyclic currents (A,B,−A,−B) have divergence (A+B,B−A,−A−B,A−B) = (p,q,−p,−q). The slack k−max(|p|,|q|) is even. Only saturated steps necessarily preserve every degree. For the partial flow with residual t=l−z, the parity cost occurs when t=0 and the unused degree is odd. Then l and the full degree have opposite parity. Averaging the two completions and taking the better gives the floor, even for unbalanced l.

For full orientations t is odd exactly on P. Reversing a directed path adds two at its initial residual and subtracts two at its final residual. The two forbidden endpoint patterns in Oriented therefore give strict improvement. Both predecessor sets have no incoming edges, hence z equals outgoing cut capacity on each. Their difference has residuals in {−1,0,1}, giving equality in the middle parity correction. This certifies the minimum over full orientations for each split.

Any crossing selector works if the replacement widths can follow the currents. A fixed child loses 2u on the cut {a,b} and 2v on {a,d}. Conversely the cut {a,c} gains 2k in each saturated child. These comparisons survive unchanged ambient edges. The family can adapt to the split in max over l of min over H. The argument does not fix one outcome for every split or allow adversarial replacement widths.

## Strict example with all four physical widths positive

Take unit edges 02,13,23 and b=(2,2,1,1). Let V have edges 03,12,23 and U have 01 and two copies of 23. Relative to G, V only loses capacity on {0,3} and {1,2}. Suppose d_V>d_G via {0,3}. Then l₀+l₃−1 exceeds both 0 and l₀−1, forcing l₃=1 and l₀=2. Its value 2 must also exceed the full-set sum, forcing l₁=−2 and l₂=−1. Here U has deficiency 1, by matching one unit on each component, and G has deficiency at least 1 by the singleton {0}. The complementary case follows by swapping 0 with 1 and 2 with 3. Thus some child always suffices. Taking l=b gives equality, so Δ=0.

At l=(0,0,−1,1) edge 32 suffices, while every full orientation has four odd residuals summing to zero. Positive cost is at least two and equals two by keeping 32 and orienting both diagonals arbitrarily. Thus O=F=2. Adaptation genuinely matters here. V fails on the exceptional split above since G can match two units along 02 and 31. U fails at (2,0,−1,−1) since G routes one unit on 02 while U cannot match any. Deletion cannot improve U.

The odd k≥3 example with b=(2,0,2,0) instead admits one fixed child. Both side paths carry one unit, and the parent and child each have deficiency max(0,s+t) on (s,0,t,0). For the isolated diagonals with alternating demand (k,−k,k,−k), the 2k saving is for that split alone. None of these cut calculations verifies the arbitrary linear-map upper estimate.
