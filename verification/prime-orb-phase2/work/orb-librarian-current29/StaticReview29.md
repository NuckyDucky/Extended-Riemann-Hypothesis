# Signed currents and boundary loads

Static review of [OrbCurrent29](OrbCurrent29.lean) at 2cb6abf5ddb4, [OrbCurrentMultiplicity29](OrbCurrentMultiplicity29.lean) at 87c085e1c460 and [OrbOddSlack29](OrbOddSlack29.lean) at 9837cc2ba0ed. The first and third import only Mathlib. The second imports the first and Data.Finset.Prod. No build or kernel result is asserted.

## Signatures and hypotheses

* [Current, lines 178–258](OrbCurrent29.lean#L178) uses the requested integer currents, natural absolute values, distance to the nearest side and two nonnegative sign tests. The inverse gives $2a=w+A+B$ and $2b=w-A+B$. At zero the only allowed sign is true. [profile](OrbCurrent29.lean#L263) splits level zero out of the sum and needs nonnegative costs. [profile_eq](OrbCurrentMultiplicity29.lean#L209) keeps the exact multiplicity for any additive commutative monoid. These agree for $w=0$ with one pair of multiplicity one.
* Current lines 16–69 and Multiplicity lines 62–102 use sum_fiberwise_of_maps_to backwards with the mapping proof before the summand. filter_filter puts the width predicate first. `Fintype.sum_prod_type` expands a product sum in the stated order. If elaboration stalls at Current 62, give sum_le_card_nsmul the explicit filtered finset and f.
* Multiplicity lines 179–207 correctly reverse card_product, then supply membership, injectivity and surjectivity to card_bij. The lower and upper charges in lines 117–147 are symmetric in the two sites. The coarse interpretation needs $w\ge2$ because $w-2$ is natural subtraction.
* OddSlack lines 19 and 59 pass the lower endpoint inequality first to sum_Icc_succ_top. Line 34 uses pow_le_pow_of_le_one in the correct antitone direction. The nonempty-axis condition at line 48 is essential. The empty tail permits $U=0$. If normalizing the entire inequality at line 35 changes the symbolic power, rewrite only the fourth power by norm_num before linarith. No definite signature error surfaced.

## Exact loads and scope

Write $m=\min(U,w-U)$ and $\mu=1$ when $2U=w$, otherwise $\mu=2$. For $m>0$ the normalized positive-slack load on either axis, counting all copies, is

$$
4\sum_{t=1}^{m-1}2^{-t}+\mu 2^{-m}=4-(8-\mu)2^{-m}.
$$

Level zero contributes four more. For $m=0$ there is no tail and level zero contributes $\mu$. Summing just the positive levels over the full square gives $4w-16+17\,2^{-w/2}$ for even $w\ge2$ and $4w-16+12\,2^{-(w-1)/2}$ for odd $w\ge1$. This follows by pairing the noncentral bins. At zero width the positive-level sum is zero. The coefficient four is sharp for arbitrary nonnegative profiles even in the interior, as in [CurrentCheck29](CurrentCheck29.md).

For ordinary coarse bins with final odd slack $1+2M=m$ and $M\ge1$, the exact tail after excluding slack one is

$$
\frac23(1-4^{-M})-\frac{4-\mu}{2}\,4^{-M}.
$$

At $M=0$ the tail is empty. In an exceptional bin $w=4M+5$, $|2U-w|=1$, the last level is instead even and has only two copies. The tail is $2/3-4^{-M}/6$, including $1/2$ at width five. Thus $2/3$ is the sharp uniform supremum even with the exceptional level. The $11/12$ estimate remains valid for the looser independent parameters in OddSlack 30 but loses the coupling between $M$ and $w$.

The useful refinement for [RankPacking](../orb-phase2-29/review/RankPacking.md#L44) is the assigned-bin count already identified in [CoarseCheck29](CoarseCheck29.md). For $w\ge3$ two extreme bins cost one group each, and every other occupied bin costs three. This gives $3n-4$ for $n$ occupied bins, with one group at $w=2$. The exact tail alone cannot remove another group in an interior bin since its four half-load items already fill two groups. The full [NetworkRank](../orb-phase2-29/review/NetworkRank.md) argument also needs legal embeddings and projected-rank control. A fractional load sum by itself cannot replace the number of groups in that argument.
