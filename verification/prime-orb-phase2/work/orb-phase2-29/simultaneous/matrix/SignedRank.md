# Linear universal rank ratio for the signed square network

Written argument. The ratio here compares a fixed linear map at the target with its largest rank on one legal signed column. The map can depend on the width. All ranks are rational unless another field is specified.

Write \(n=2^w\) and \(X_{abcd}=\delta_{ac}\delta_{bd}\). At split \((u,v)\) the internal dimensions alternate as \(2^u,2^v,2^u,2^v\) around \(AB,BC,CD,DA\), with \(u+v\le w\). A column is the contraction of four independently chosen tables. Call a column signed if every entry of every table belongs to \(\{-1,0,1\}\). For a linear map \(\Psi\) from four-tensors to rectangular matrices let \(R\) and \(R_\pm\) denote its maximum ranks on unrestricted and signed columns, respectively, over all legal splits. For \(w\ge1\),
\[
 \boxed{\quad \mathop{\mathrm{rank}}\nolimits\Psi(X)
      \le (394w-198)\,R
      \le \frac{81}{16}(394w-198)\,R_\pm.\quad}
\]
At \(w=0\) the target is itself a signed column. The first inequality works over any infinite field. The second works whenever the three scalars are distinct. Side dimensions of the output can be arbitrary finite integers. No common change of basis for different maps is required.

The main components are the exterior and square flow construction proposed in the session, the independent [network check](../../review/NetworkRank.md), grouping by a diagonal of the width triangle, and a multiplicity argument on a product set. The last two steps and the extension to stacked equations are given below.

## Signing the tables

Let \(P\) be a nonzero polynomial in \(m\) variables over a field, of total degree \(D\). At a point \(a\) let \(\mu(P,a)\) be the smallest total degree of a nonzero monomial in \(P(a+z)\). For a nonempty finite set \(S\) the average of \(\mu(P,a)\) on \(S^m\) is at most \(D/|S|\).

Here is a proof. The zero-variable case is constant. Write \(P(x,y)=\sum_{i=0}^d x^i P_i(y)\) with \(P_d\ne0\). Fix \(b\) in the smaller grid and choose a monomial of degree \(e=\mu(P_d,b)\) with nonzero coefficient in \(P_d(b+z)\). Its coefficient in \(P(x,b+z)\) is a univariate polynomial \(g(x)\) of degree \(d\). Thus \(\mu(P,(a,b))\le e+\mu(g,a)\). Univariate root multiplicities sum to at most \(d\). Averaging over \(a\) then \(b\) gives the stated bound since \(\deg P_d\le D-d\).

For a matrix pencil affine in the entries of **one** table and maximum rank \(r>0\), choose a nonzero \(r\)-minor \(P\). Its degree is at most \(r\). At \(a\), a constant invertible row operation within the minor makes at least \(r-\mathop{\mathrm{rank}}\nolimits M(a)\) rows vanish at \(a\). Every determinant term in its translated expansion therefore has at least that order. Consequently
\[
 \mathbb E_{a\in S^m}\mathop{\mathrm{rank}}\nolimits M(a)
 \ \ge\ (1-1/|S|)\,r.
\]
The rank-zero case is immediate. The same estimate holds relative to the rank at any fixed initial table. Replace the four tables one at a time by independent ternary tables, conditioning on earlier choices. The expected final rank is at least \((2/3)^4\) times the initial rank. In particular this proves \(R\le(81/16)R_\pm\) **at a fixed split** as well. For the two unrestricted product families the cost is just \(9/4\). For strict two-point signs the respective factors are \(16\) and \(4\). The bound for additional allowed integer heights follows by using a larger set \(S\).

The same reasoning applies to a vertical stack of any number of outputs at specified splits. Treat all first tables as one variable block, then all second tables and so on. Each step is still affine in the varying block. The cost of signing all the columns at once is \(81/16\), independent of the number of columns. This applies when table entries vary freely and independently at their prescribed sizes.

For a single unrestricted pencil, the factor \(3/2\) cannot be uniformly decreased. Use the diagonal pencil whose entries are \(x_i+x_j,x_i-x_j\) over all \(i<j\). With a proportion \(t\) of nonzero ternary coordinates, the fraction of zero diagonal entries is \((1-t)^2+t^2/2+O(1/m)\), uniformly in \(t\). Its limiting minimum is \(1/3\), and the generic pencil has full rank. Tensor products of two such pencils show sharpness of \(9/4\) for an isolated product family. This example does not establish sharpness of \(81/16\) for four-site contractions.

## The contraction estimate at one split

Fix a split and any fixed linear map \(\Phi\), possibly obtained by restricting output columns and projecting output rows of \(\Psi\). Let \(r\) be its maximum rank on networks at this split. Give each end of every internal edge a separate label. The tensor \(Y\) obtained by evaluating \(\Phi\) on four basis tables has entries \(\Phi(e_{abcd})\) times the product of the four edge-equality indicators.

At a maximum-rank network perturb table \(i\) by \(s_i\) times a chosen basis table, yielding a matrix polynomial \(M(s)\). Choose \(r\) pivot rows \(P\) and columns \(Q\) of its constant term. The identity
\[
 M=M_{:,Q}(M_{P,Q})^{-1} M_{P,:}
\]
holds in formal power series. Indeed the pivot determinant is a unit there and all larger minors vanish identically by the infinite-field hypothesis. At rank zero every coefficient vanishes. Group the two rightmost factors and take the coefficient of \(s_A s_B s_C s_D\). This gives
\[
 Y=\sum_{S\subseteq\{A,B,C,D\}} L_S R_{S^c}
\]
with inner dimension \(r\), where each factor depends only on the indicated vertices and their labels. To see this for the inverse, set all other parameters to zero before taking a coefficient.

For any tensor \(Z\) of auxiliary operators, write \(b_S(Z)\) for the rank placing the labels of \(S\) on the row side and the other labels on the column side, with auxiliary rows and columns unchanged. Direct block multiplication gives
\[
 \mathop{\mathrm{rank}}\nolimits\sum_{\text{labels}}Y\otimes Z \ \le\ r\sum_S b_S(Z).
\]
Indeed for each \(S\) one multiplies the block matrix of \(Z\), tensored with an identity of size \(r\), by concatenations of the left and right factors.

## Equal parity and exact flow

Use \(J_w=\{-w,-w+2,\ldots,w\}\). For \(l\in J_w\cup\{-w-2\}\) put \(x_l=2^{l+1}\) and \(h_l=\lfloor(n+1)x_l/(1+x_l)\rfloor\). Thus \(h_{-w-2}=0,\ h_w=n\). On exterior degree \(h\) let \(E_{ac}=\epsilon_a\iota_c\) and \(F_{ac}=\iota_a\epsilon_c\), using exterior multiplication and contraction. Repeat independent copies at each degree to reach a common dimension \(D\) and fix identifications. With label \(a\) on rows and \(c\) on columns, the ranks divided by \(D\) are at most \(h/(n-h+1)\) and \((n-h)/(h+1)\) respectively by factoring through degrees \(h-1,h+1\). These bounds also hold at the endpoints, using zero maps where appropriate. At degree \(h_l\) the bounds are at most \(x_l\) and \(1/x_l\) by the floor inequalities. Reversing the labels of \(E\) gives \(I-F\).

Set \(K_l=E_{h_l}-E_{h_{l-2}}\). Then \(\sum_l K_l=I\), with blocks \(\delta_{ac} I_D\). The normalized forward rank is at most \(x_l+x_{l-2}=(5/2)2^l\). In reverse the two identities cancel and the bound is \(1/x_l+1/x_{l-2}=(5/2)2^{-l}\). When both labels are on the same side, the normalized rank is at most one.

Use independent copies on \(ac\) and \(bd\), with degrees indexed by \(l,k\in J_w\). Set \(x=(l-k)/2,\ y=(l+k)/2,\ u=|x|,\ v=|y|\). These are integers and \(u+v=\max(|l|,|k|)\). Around \(AB,BC,CD,DA\) use signed clockwise flows \(x,y,-x,-y\). The net outflows are \(l,k,-l,-k\). On a directed edge of dimension \(b\) with tail label \(i\) and head label \(j\), append \(M_{ij}=|i\rangle\langle j|\) on a fresh auxiliary of dimension \(b\). Summation against edge equality gives the identity. Normalized ranks are \(1/b\) if only the tail belongs to \(S\), \(b\) if only the head belongs to \(S\), and at most one when both or neither do. These follow from an outer product, a permutation matrix and the auxiliary dimension, respectively.

Tensoring the two exterior differences and the four edge operators cancels every power of two from the outflows on each cut. Each opposite pair contributes constants \(1,5/2,5/2,1\) for the four membership choices. Thus the sum of all sixteen normalized ranks is at most \(7^2=49\). Edge equality contracts away the added auxiliaries. With
\[
 Z_{lk}(\Phi)=\sum_{a,b,c,d}\Phi(e_{abcd})\otimes (K_l)_{ac}\otimes (K_k)_{bd}
\]
we have
\[
 \mathop{\mathrm{rank}}\nolimits Z_{lk}(\Phi)\le49 D^2 r,
 \qquad \sum_{l,k}Z_{lk}(\Phi)=\Phi(X)\otimes I_{D^2}.
\]
The map \(Z_{lk}\) commutes with every restriction and quotient on the two matrix spaces of \(\Phi\), after tensoring those linear maps with the auxiliary identity.

## Grouping inside the triangle

Take a collection of distinct splits \((u_i,v_i)\) with
\[
 \sum_i2^{u_i}\le2^U,\qquad \sum_i2^{v_i}\le2^V,\qquad U+V\le w.
\]
Every linear combination of one network per split is itself an unrestricted network at \((U,V)\). Embed separate summand labels disjointly on each edge. Each table is zero unless its two incident indices belong to the same summand. Since the cycle is connected, a surviving labeling uses a single summand throughout. Place its scalar in any one table. Padding by zero entries respects the larger edge dimensions.

Start with the original source and target spaces of the output matrices. At step \(i\), maximize the rank at split \(i\) after the current domain restriction and codomain quotient. Choose one such matrix \(P_i\) in original coordinates, let \(r_i\) be its current rank, and update the domain to its current kernel and the codomain by quotienting its current image. These are nested operations. Each costs \(r_i\) dimensions on each side.

**Rank accounting.** There is a linear combination of the \(P_i\) of rank at least \(\sum_i r_i\). Induct from the end of the sequence. In the current spaces put the current pivot in the block form \(\mathop{\mathrm{diag}}\nolimits(I_{r_i},0)\). By induction a combination \(B\) of later matrices has a lower-right block of rank at least \(s=\sum_{j>i}r_j\). Add \(tB\) to the current pivot. A minor using the pivot rows and columns together with a nonzero \(s\)-minor of that lower-right block has coefficient of \(t^s\) equal to the latter determinant. Every lower row already contributes a factor \(t\), so only the constant pivot block contributes at this degree. An infinite field supplies a scalar where this minor survives. The rank-zero cases use the same argument with the empty minor. Thus \(\sum_i r_i\le R\) by the network embedding above.

For every split in the collection, apply the exterior argument at its own stage of projection. At most four charge pairs use that split, because there are at most two signs each for \(x\) and \(y\). The last common projection only decreases the rank of each such block. On this single final projection the sum of their ranks is at most \(196D^2\sum_i r_i\). Restoring the omitted columns and rows of the **sum** costs at most \(2D^2\sum_i r_i\), once for the entire collection. The collection therefore costs at most \(198D^2R\).

There are \(4w\) boundary pairs where \(\max(|l|,|k|)=w\). Charge these individually at \(49D^2R\). The remaining pairs satisfy \(u+v\le w-2\), with \(v-u\) of the same parity as \(w\). Group by \(v-u\), giving at most \(w-1\) collections. Along each such diagonal both widths increase together. Their geometric sums satisfy the embedding bounds with \(U=u_{\max}+1,\ V=v_{\max}+1\). The total normalized cost is at most
\[
 49\cdot4w+198(w-1)=394w-198.
\]
This proves the displayed bound, including \(w=1\) where the interior is empty. The grouping operates on the ranks of projected output matrices. It does not combine the exterior differences into a single tensor of the same charge.

## Why grouping the physical charges alone would fail

Suppose a sum of physical auxiliary tensors gives \(\delta_{ac}\delta_{bd}I\), and each summand of charge \((l,k)\) has normalized rank at most \(c_{lk}2^{\sigma l+\tau k}\) on the four cuts choosing one member of each opposite pair, with \(\sigma,\tau\in\{1,-1\}\) denoting which members are chosen. For each integer \(p\) between \(-w\) and \(w\), take matrix units on a subset of \(2^{|p|}\) alphabet labels, zero elsewhere, with labels reversed for negative \(p\). Their diagonal sum is the identity and their normalized forward and reverse ranks are \(2^{-p},2^p\). Use two such probes \(p,q\) independently and contract the physical labels. The result on the target has normalized rank one. On a summand the two block ranks multiply as an upper bound, by factoring each flattening and summing the paired labels. Choosing the best cut gives at most \(c_{lk}2^{-|l-p|-|k-q|}\). Summing over \(p,q\) proves
\[
 (2w+1)^2\le9\sum c_{lk}.
\]
So a direct triangle inequality on such single-charge tensors would necessarily pay quadratic cost. The projected rank argument avoids this obstacle.

## Stacked equations

Take \(K=\frac{81}{16}(394w-198)\), \(w\ge1\), and \(T=\mathop{\mathrm{rank}}\nolimits\Psi(X)\). Select signed columns successively by maximizing the rank on the common kernel of the earlier matrices. Let \(\rho_j\) be the rank of the vertical stack so far, with \(\rho_0=0\). That kernel has codimension \(\rho_j\). Restriction to it decreases target rank by at most \(\rho_j\). The universal estimate just proved applies to the restricted map, and the selected rank is exactly \(\rho_{j+1}-\rho_j\) by rank-nullity. Consequently
\[
 \rho_j\ \ge\ \left(1-(1-1/K)^j\right)T .
\]
The same construction works from a single list-independent map even if its coefficients are rational and arbitrarily large. If a fixed fraction \(\rho_j/T\le\eta<1\) is required for every signed list, then for \(T>0\) this forces \(j\le K\log(1/(1-\eta))\).

In particular the [matrix criterion](Review.md) at fixed \(h,b,E\) requires \(\eta=h/(h+b+E+6)<1\) even when one can choose the minor size \(s\le T\). A single map at that width cannot certify all longer lists by this test. A map selected after seeing the list is a different quantifier order. Neither the existence of separating tests more generally nor their heights are bounded by this argument.

## Matching order from bit flattenings

For \(j=0,\ldots,w\), split \(b,d\) into two labels of sizes \(2^j,2^{w-j}\). Use rows \((a,b_1,d_2)\) and columns \((c,b_2,d_1)\). Each target is a permutation matrix of rank \(n^2\). An ordinary product \(U_{ab}V_{cd}\) has rank at most \(2^{2(w-j)}\) by the two factors. A reflected product \(A_{ad}B_{bc}\) has rank at most \(2^{2j}\). A network at \((u,v)\) has an expansion of length \(4^v\) in ordinary products or \(4^u\) in reflected products. The ratio of its rank in this flattening to \(n^2\) is at most
\[
 \min(4^{v-j},4^{u+j-w})\le4^{-|j-v|}.
\]
Use the direct sum of all these maps. Its target rank is \((w+1)n^2\) and each legal column has rank at most \((5/3)n^2\), because \(\sum_{a\in\mathbb Z}4^{-|a|}=5/3\). This is a map with zero-one coefficients. The universal ratio is therefore at least \(3(w+1)/5\), also when restricted to signed columns. A vertical stack of \(j\) terms has rank at most the sum of the individual ranks, so the order of the stacked limitation for a fixed fractional loss is attained as well.
