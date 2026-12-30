# Sharp order in the width for the linear rank barrier

This checks the projected-rank packing argument from the simultaneous investigation and gives an explicit deterministic choice of degrees. Use [NetworkRank](NetworkRank.md) and its conventions. Over any infinite field, one obtains for \(w\ge2\)
\[
 \frac35(w+1)\ \le\ \sup_{\Psi\ne0}
 \frac{\mathop{\mathrm{rank}}\nolimits\Psi(X)}{R}
 \ \le\ \frac{441}{4}\left(3\lceil w/2\rceil+6\right).
\]
For even \(w\) the parentheses on the right can be replaced by \(3w/2\). For ternary entries in characteristic zero the lower bound still holds and the upper bound receives factor \(81/16\). These statements concern linear maps to matrices.

## Packing projected ranks

For a list of charge pairs indexed by \(i\), use the associated splits \(u_i,v_i\) from NetworkRank. Suppose the indices are packed in groups, where for each group \(G\) there is a \(j\in[0,w]\) such that
\[
 \sum_{i\in G}2^{u_i}\le 2^j,\qquad
 \sum_{i\in G}2^{v_i}\le 2^{w-j}.
\]
Then any linear combination of contractions chosen for these indices is one legal contraction. Embed the labels of each edge into disjoint intervals of the enlarged edge label set. At each vertex keep only blocks with the same index on both incident edges. The cycle is connected, so a surviving global assignment has one index throughout. Scalar coefficients can be placed at a single vertex of each block.

In any order run through all indices. At index \(i\) choose a contraction maximizing the output rank at that split, after the domain restrictions and codomain quotients already in force. Write \(P_i\) for this projected matrix and \(r_i\) for its rank. Restrict further to its kernel and quotient further by its image. Each later projection factors through every earlier one. This costs at most \(2\sum_i r_i\) in recovering the rank of the original \(\Psi(X)\).

For each group, \(\sum_{i\in G}r_i\le R\). Indeed use descending induction inside that group. If the linear combination of later chosen matrices has rank at least \(s\) after the current kernel and image projection, in pivot coordinates for \(P_i\) its lower right block has an invertible \(s\)-minor. Add \(t\) times this combination to \(P_i\). The determinant obtained from the pivot block and that minor has coefficient of \(t^s\) equal to the product of their determinants. Some scalar \(t\) therefore works. Intervening projections from other groups can only reduce ranks. The initial combination is an admissible contraction by the packing. The same proof gives the group inequality for every admissible subset, even if subsets overlap.

Apply the Schur argument to the projected map at each step, before killing \(P_i\). In passing to the final projection, the terms indexed by the empty set and by the full set vanish. The former has image inside \({\rm im}\,P_i\), and the latter vanishes on \(\ker P_i\). Each had rank allowance exactly one times \(r_i\) after normalization. Their savings pay all the rank recovery costs. Thus if the sum of all sixteen cut constants is at most \(C\) per charge pair, the bound is \(C\sum_i r_i\le C R\) times the number of groups.

## Coarse exterior degrees

Let \(W=w-2\). Use all charges \(l\) in
\[
 \mathcal L=\{\pm(W-4m): m\ge0,\ 4m\le W\}.
\]
If \(W\equiv3\bmod4\), adjoin the exceptional charges \(\pm1\). The charges are integral of parity \(w\). Consecutive gaps are two or four. Add fictitious endpoints \(-W-4,W+4\) when computing gaps. For each real charge \(l\) with successor \(l'\), use threshold \(z_l=2^{(l+l')/2}\) and exterior degree
\[
 h_l=\left\lfloor (n+1)z_l/(1+z_l)\right\rfloor.
\]
Use predecessor degree zero before the first charge. The last threshold is \(n\), so the last degree is \(n\). The differences \(K_l\) telescope to \(I\). If the gaps below and above \(l\) are \(2a,2b\) respectively, the normalized forward and reverse ranks of \(K_l\), relative to \(2^l,2^{-l}\), are at most
\[
 2^b+2^{-a},\qquad 2^a+2^{-b}.
\]
For the first charge the fictitious predecessor threshold is \(1/n\), so the same bounds hold at both ends. The sum of these constants is at most \(2(4+1/4)=8.5\). Therefore for each pair of charges the sum over all sixteen cuts is at most \((2+8.5)^2=441/4\).

## Packing the indices

For a pair \(l,k\), put \(L=\max(|l|,|k|)\), \(b=\min(|l|,|k|)\). The two widths are \(u=|l-k|/2\) and \(v=|l+k|/2\). Assign to bin \(j=u+(w-L)/2=(w\pm b)/2\). The two relative loads at this bin are identical and equal to \(2^{-(w-L)/2}\). For a fixed bin and fixed \(L\) there are at most four pairs, since \(u,v\) determine \(l-k,l+k\) up to their two signs.

There are at most \(2(\lfloor W/4\rfloor+1)\) ordinary bins, one for each sign of each ordinary \(b\), with duplicates at zero removed. This gives at most \(\lceil w/2\rceil\) bins, exactly \(w/2\) for even \(w\). In each, the \(L=W\) terms have load \(1/2\), so two groups suffice. The remaining ordinary \(L=W-4m,\ m\ge1\) all fit in one more group, since \(4\sum_{m\ge1}2^{-1-2m}=2/3\). In the exceptional case there are two more bins for \(b=1\). They obey the same estimates, and \(L=1\) occurs only in these bins. For \(w\ge9\) its extra load at most \(4\cdot2^{-(w-1)/2}\le1/4\) still fits in the third group. For \(w=5\), there are at most two pairs per exceptional bin with \(L=1\), total load \(1/2\), and no other ordinary \(L\) below \(W\). This proves the upper bound.

## Lower bound

For each \(j=0,\dots,w\), split \(b,d\) into \(j\) leading bits and \(w-j\) trailing bits. Use the [bit flattening](RankBarrier.md) with rows \((a,b_1,d_2)\), columns \((c,b_2,d_1)\). Take the block direct sum of all \(w+1\) maps. The output on \(X\) has rank \((w+1)n^2\). A legal contraction with horizontal width \(u\) and vertical width \(v\) is a sum of at most \(4^v\) first-cut products and also of at most \(4^u\) second-cut products. Its rank in the \(j\)-block is at most
\[
 \min(4^{v+w-j},4^{u+j})\le n^2 4^{-|v-j|}.
\]
The total is at most \(5n^2/3\) by the two-sided geometric sum. This proves the claimed lower bound.

## Grid factor for arbitrary four-linear maps

The grid loss \(81/16\) cannot be uniformly reduced for general four-linear matrix polynomials. In \(m\) variables take a diagonal matrix with entries \(x_i+x_j,x_i-x_j\) for all \(i<j\). Its generic rank is \(m(m-1)\). On the ternary cube with \(t\) nonzero coordinates the number of zeros equals \(2\binom{m-t}{2}+\binom t2\), whose minimum is \(m^2/3+O(m)\). Tensoring four independent copies gives a ratio tending to \((3/2)^4\). Sharpness for the network maximum over all splits does not follow from this example.
