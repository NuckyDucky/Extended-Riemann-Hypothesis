# Adaptive uncrossing and the cost of full orientation

Private written comparison with Oriented.md and GraphRank.md. All moves here saturate u+v=k. Run `python -I -B UncrossSmall29.py` from this folder. No Lean claim.

## The quantifier is essential

Let Z(G) be the set of full bit divergences. For **every** eligible choice of crossing, Z(G) is strictly contained in the union of Z(H) over its k+1 saturated children. Inclusion follows by keeping untouched bits and applying A=(p−q)/2, B=(p+q)/2, u=k−|B|, v=|B| to the selected bits. Repetition permits any adaptive crossing selector. For strictness, the cut {a,c} gains 2k capacity in every child. Orient every edge on that cut outwards to exhibit a new divergence.

Conversely **every fixed child** misses some parent divergence. The cut {a,b} loses 2u, and {a,d} loses 2v. At least one loss is positive. Orient the parent outwards across that cut. All three cut comparisons hold in arbitrary ambient graphs with parallel edges and unchanged loops. Thus the minimum full-orientation cost over children cannot increase, and can decrease. Taking l equal to a new child divergence and b=|l| exhibits a strict decrease. For the isolated two k-bit diagonals, l=(k,−k,k,−k) saves 2k in ordinary deficiency too. This is a split-specific saving.

## Sharp savings over the orientation estimate

For odd k≥3 use just the two k-bit diagonals and physical widths (2,0,2,0). The split (2,0,−2,0) has d_G=0. All four full divergences are odd. The residual has total zero and four odd entries, so the positive sum is at least two. Orienting both diagonals with net one attains two. Nevertheless **one fixed child** with u=1, v=k−1 routes two units from a to c on the two disjoint side paths. For every allowed split (s,0,t,0), its deficiency and the parent's both equal max(0,s+t), by matching opposite signs up to min(|s|,|t|) and taking the empty or full cut for the lower bound. Hence Δ=0 despite a full-orientation charge of two at the displayed split. This argument also works for any even common physical width up to k−1 with u=(k−1)/2. At width k the odd example in Oriented.md instead loses one.

## Independent enumeration

The checker computes Z by direct integer sums, verifies parent inclusion for each crossing separately, visits every descendant, and checks the cyclic length energy decreases by at least 2k. The state count includes descendants whose multiplicities exceed the starting bound.

| Sites | Initial widths | k | States | Crossing choices | Parent divergence checks | Fixed children missing a parent divergence |
|---|---|---|---|---|---|---|
|4|0–2|1|1204|414|24921|828/828|
|4|0–2|2|914|81|5751|243/243|
|5|0–1|1|3235|2740|201425|5480/5480|

Every union was strict. Separately, for k=1 through 64, the script verifies the local rule on every signed pair, evaluates all 16 cuts on the isolated-square examples, and checks all splits for physical widths (1,1,1,1) and, for odd k≥3, (2,0,2,0). It does not test arbitrary matrix maps or implement a minimum-cost orientation solver.
