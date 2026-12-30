# Arbitrary network comparisons by cut ranks

Here is a way to compute the exponential advantage of **any linear map into matrices** when comparing a tensor network with a family of other networks. The witness for the lower estimate is an ordinary rearrangement of the physical bits. The upper estimate permits unbounded matrix sizes and coefficients, all common domain restrictions and range quotients, and choices of the linear map at the given dimensions. This is a written mathematical argument.

## The comparison

Take \(N\) labeled vertices, each with an external alphabet of \(2^{b_i}\) states, \(b_i\ge0\). A graph \(G\) has integer edge capacities \(g_e\ge0\). A network on \(G\) is a contraction of one arbitrary table per vertex, depending on its own physical letter and all incident edge labels, where the ends of an edge of capacity \(g_e\) share a label with \(2^{g_e}\) states. Parallel edges can be merged. Loops do not affect cuts and can be treated locally. Write \(c_G(B)\) for the capacity crossing a vertex subset \(B\). Let \(\mathcal H\) be any nonempty family of comparison graphs on the same vertices.

For integer vectors \(l\) with \(l_i=-b_i,-b_i+2,\ldots,b_i\), write \(l(B)=\sum_{i\in B} l_i\) and put
\[
 d_G(l)=\max_B\{ l(B)-c_G(B)\},\qquad
 \Delta=\max_l\left(\min_{H\in\mathcal H} d_H(l)-d_G(l)\right).
\]
One may use a family of any size since these values range over bounded integers. Consider any nonzero linear map \(\Psi\) from the space of physical tensors to finite rectangular matrices. Let \(R_G(\Psi)\) be the maximum output rank on networks on \(G\) and \(R_{\mathcal H}(\Psi)\) the maximum over all the alternatives. The denominator is positive because even a network with all edge labels pinned can realize every physical basis vector.

Over an infinite field,
\[
 \boxed{\quad 2^\Delta\ \le\
 \sup_{\Psi\ne0}\frac{R_G(\Psi)}{R_{\mathcal H}(\Psi)}
 \ \le\ 2^\Delta\, 5^N\prod_i(b_i+1).\quad} \tag{1}
\]
If the comparison tables must use a fixed grid of \(s\ge2\) distinct elements, the upper bound takes an extra factor \((s/(s-1))^N\). The lower bound still works when the input tables are restricted to zero and one. In particular this applies over the rationals with signed tables on both sides. Over a finite field one may work in an infinite extension and use the grid factor for the original field. The unrestricted numerator bound even holds for **each** tensor \(T\) with
\(\mathop{\mathrm{rank}}\nolimits T_{B|B^c}\le 2^{c_G(B)}\)
on every vertex cut, irrespective of its construction. Graph networks obey these inequalities by fixing the crossing labels.

For one comparison graph \(H\), the exponent simplifies to
\[
 \Delta=\max_{S}\left(\min_{B}\{c_G(B)+b(S\triangle B)\}
                  -\min_{B}\{c_H(B)+b(S\triangle B)\}\right),
 \qquad b(U)=\sum_{i\in U} b_i .
 \tag{2}
\]
Indeed for any \(l\), choose \(S\) attaining \(d_H(l)\). Replace \(l\) by \(l'\) equal to \(b_i\) on \(S\) and \(-b_i\) outside. The increase in any \(l(B)\) is at most the increase in \(l(S)\), so the gap cannot decrease. At this vector \(d_G(l')=b(S)-\min_B\{c_G(B)+b(S\triangle B)\}\), and likewise for \(H\). For a family the same \(S\) need not serve all graphs.

## Lower bound

Put \(r_i=(b_i+l_i)/2,\ s_i=(b_i-l_i)/2\). Use \(r_i\) row bits and \(s_i\) column bits at vertex \(i\).

The maximum rank at this flattening is exactly \(2^{\sum r_i-d_G(l)}\). Add a source with capacity \(r_i\) to vertex \(i\) and a sink with capacity \(s_i\) from it. The cut with vertices \(B\) on the source side has cost \(\sum r_i-l(B)+c_G(B)\). A cut bounds rank by fixing those crossing bits. Conversely route an integral maximum flow. Concretely replace each undirected edge by two directed arcs of that capacity. Repeatedly augment by an integral amount on residual paths, stopping when there is none. The vertices reachable from the source then give a cut of the flow value. Cancel opposite flows and cycles. Use one physical row bit, one physical column bit and one bit per traversed edge for each unit path. Local equality constraints on successive bits and pins on unused bits exhibit a permutation submatrix of size two raised to the flow value. A path through just one vertex works too. These tables are binary. The same computation applies to each \(H\). Taking the best \(l\) proves the first inequality in (1). In particular \(\Delta\ge0\) by taking all \(l_i=b_i\).

## The two auxiliary constructions

Use the [exterior differences and matrix units](RankMethod.md). The details needed here are as follows.

* On a pair of labels of size \(2^{b_i}\), there is a common auxiliary dimension \(D_i\) and a decomposition of \(\delta_{xy}I_{D_i}\) into operators \(K_{l_i}(x,y)\) over the \(b_i+1\) choices of \(l_i\). With auxiliary rows and columns always fixed, the normalized block rank (rank divided by \(D_i\)) is at most \(5\cdot 2^{l_i}/2\) with \(x\) on the row side and \(y\) on the column side, at most \(5\cdot2^{-l_i}/2\) in reverse, and at most one if both labels are on one side. The case \(b_i=0\) uses just the scalar identity.
* For an oriented edge with \(q\) active bits attach the matrix units \(|u\rangle\langle v|\) to the tail and head labels. The normalized crossing bounds are \(2^{-q}\) forward and \(2^q\) in reverse.
  The same-side bound is one. Summing over equal labels gives an auxiliary identity. Every unused bit may be pinned to zero at both ends, so a partial flow costs exactly its active width.

### A simultaneous bound for all cuts

Let \(D=\prod_iD_i\). Insert the first decomposition **only at the physical legs** of \(T\). For a fixed vector \(l\), write
\[
 A_l(x)=\sum_y T(y)\bigotimes_i K_{l_i}(x_i,y_i).
\]
Then \(\sum_l A_l(x)=T(x)I_D\). For any subset \(S\) put the external labels \(x_i\) for \(i\in S\) with the auxiliary rows, and all others with the auxiliary columns. For arbitrary \(B\), treat the original labels \(y_i\) as row labels precisely on \(B\). Applying the block ranks and a rank factorization of \(T\) on \(B\) gives
\[
 D^{-1}\mathop{\mathrm{rank}}\nolimits_S A_l
 \le (5/2)^N 2^{c_G(B)+l(S)-l(B)} .
\]
Indeed \(T\) is a sum of at most \(2^{c_G(B)}\) row times column functions in the \(y\) labels, and for each such product the contraction acts separately on the two sides of the tensor product matrix. Choose \(B\) attaining \(d_G(l)\), giving \((5/2)^N 2^{l(S)-d_G(l)}\).

Choose \(H\) minimizing \(d_H(l)\). In \(H\), route as much as possible from the positive to the negative parts of \(l\), with source capacities \(l_i^+\) and sink capacities \(l_i^-\). Let \(z\) be the net outflow at the vertices, counting only the internal edges. The same cut formula gives
\[
 \sum_i(l_i-z_i)_+=d_H(l).
\]
Indeed the left side is precisely the unused source capacity. Consequently \(l(S)-z(S)\le d_H(l)\) on **every** cut simultaneously.

Attach the matrix units of this flow to \(A_l\). Let \(Z\) be the resulting tensor on the physical and all independent incident labels at every vertex, with total auxiliary dimension \(D'\). For every site subset \(S\) its normalized rank is bounded by
\[
 (D')^{-1}\mathop{\mathrm{rank}}\nolimits_S Z
 \le (5/2)^N 2^{l(S)-d_G(l)-z(S)}
 \le (5/2)^N2^\Delta .
 \tag{3}
\]
Contracting with equality at the two ends of each edge returns \(A_l\) tensored with identity matrices. The flow and the graph depend only on the capacities and \(l\).

### From labels back to the tested matrices

For clarity, let \(R\) be the maximum rank on unrestricted \(H\)-networks. The matrix-valued coefficient of the product of one local table variable per vertex is
\[
 C(x,\text{edge ends})=\Psi(e_x)\prod_{\text{edges}}[\text{the ends agree}].
\]
By expansion at a maximizing tuple this equals a sum over \(S\subseteq V\) of products \(P_S Q_{S^c}\) of inner dimension \(R\). Each factor uses only its own sites. Indeed all larger minors vanish identically over the infinite field. Fix an invertible pivot minor of size \(R\), and perturb each table separately by a formal variable times the desired elementary entry. The output matrix is the product of its pivot columns with the inverse pivot minor times its pivot rows. Group the latter two factors. Taking the squarefree coefficient in all perturbations gives the asserted \(2^N\) products. The zero-rank case is immediate.

Now sum \(C\otimes Z\) over all the labels. For each product this is a matrix of rank at most \(R\mathop{\mathrm{rank}}\nolimits_S Z\), by sandwiching the flattened \(Z\) tensored with a size \(R\) identity between the two collecting matrices. The sum on the other hand is \(\sum_x \Psi(e_x)\otimes A_l(x)\) with extra identities from the active edge bits. Removing these identities and applying (3) bounds the rank for this \(l\) by \(D\,5^N2^\Delta R\).

Sum over \(l\) and remove the size \(D\) identity to obtain (1). In fact this proves the finer bound
\[
 \mathop{\mathrm{rank}}\nolimits\Psi(T)\le
 5^N\sum_l 2^{d_{H_l}(l)-d_G(l)}R_{H_l}(\Psi)
 \tag{4}
\]
for any prescribed choices \(H_l\). The [grid estimate](RankMethod.md) loses at most \(s/(s-1)\) per site. Equivalently, choose \(l\) with probability proportional to the scalar weight in (4), then a grid network on \(H_l\) with entries independent uniform. The expected rank of the output is at least the target rank divided by
\[
 5^N (s/(s-1))^N \sum_l 2^{d_{H_l}(l)-d_G(l)}.
\]
This **one distribution** serves every linear map and every admissible \(T\). It follows by averaging one table at a time, using the multiplicity bound on the maximizing minor for the remaining free choices.

## Consequence for the exponent

At fixed \(N\) with \(b_i=O(w)\), the difference between the optimal base-two logarithmic rank gap and \(\Delta\) is \(O_N(\log(w+2))\). This compares the *best* linear map with one physical bit rearrangement. In particular a fixed positive exponential advantage in \(w\) can occur only if some such rearrangement already has an exponential advantage. It remains possible for a more general map to improve polynomial factors. And if a list is fixed first, its entries need not range over all networks of their stated graphs. These are essential qualifications.

The [application to uncrossing](Oriented.md) and the [multilinear extension](Stacks.md) use only this comparison and elementary linear algebra.
