# The optimal degree of the width factor in network rank comparisons

Use the notation, field and arbitrary local tables of [GraphRank](../../GraphRank.md). This is a written proof. For \(N\ge3\) set
\[
 Q(b)=\sum_{i<j}\prod_{k\notin\{i,j\}}(b_k+1),\qquad
 b_*=\max_i b_i .
\]
Then, on any infinite field,
\[
 \boxed{\quad
 2^\Delta\ \le\ \sup_{\Psi\ne0}R_G(\Psi)/R_{\mathcal H}(\Psi)
 \ \le\ C_N Q(b) 2^\Delta .
 \quad}                                                     \tag{1}
\]
One possible constant, with \(K=2N^2\), is
\[
 C_N=3^N\bigl[2^N+2N(2^{N-1}+N)+48N^2+36(K+1+2N^2K)\bigr].
\]
In particular the upper bound is \(O_N((1+b_*)^{N-2}2^\Delta)\). For each fixed \(N\ge3\) the exponent \(N-2\) is best possible, even for \(\Delta=0\) and binary tables on the numerator side. The lower examples allow a family of alternative graphs. The upper bound also works for each individual numerator tensor \(T\) satisfying all the \(G\) cut-rank constraints, and the grid multiplier \((s/(s-1))^N\) in GraphRank still applies when the denominator tables are restricted to a grid of \(s\ge2\) distinct elements.

For \(N=1\) the ratio is one. For \(N=2\) the sharp ratio is exactly \(2^\Delta\). The attainable tensors are precisely the matrices of rank at most the smaller of the two alphabet sizes and the edge dimension. Take the greatest such bound on the alternative side. If it is smaller than the numerator bound, split any numerator matrix into rank blocks of that smaller size. The bounds are powers of two, and their quotient is attained by the matrix flattening. Otherwise use a nonzero scalar functional. These values agree with the single-graph formula of GraphRank.

## An interval estimate

For each site use the aligned exterior operators of [Transfer](../matrix/Transfer.md), with consecutive charges \(-b_i,-b_i+2,\ldots,b_i\). Between charges \(a,a+2\) take threshold \(z=2^{a+1}\) and degree
\(\lfloor(2^{b_i}+1)z/(1+z)\rfloor\).
Use degrees zero and \(2^{b_i}\) at the two ends. The successive differences \(K_{i,a}(x_i,y_i)\) sum to \(\delta_{x_i y_i}I_{D_i}\). For any interval \([u,v]\) of charges put \(K_{i,[u,v]}=\sum_{a\in[u,v]} K_{i,a}\). With auxiliary rows and columns fixed, the following ranks are divided by \(D_i\).

* With \(x_i\) on rows and \(y_i\) on columns the rank is at most \(2\cdot2^v\).
* With \(x_i\) on columns and \(y_i\) on rows the rank is at most \(2\cdot2^{-u}\).
* With \(x_i,y_i\) on the same side the rank is at most one.

Indeed the sum telescopes, and the column-space inclusions in Transfer compose along a chain, as do the reverse inclusions using full transposes of the intertwining maps. The threshold gives \(e_h\le z,\ f_h\le1/z\), with the endpoint costs bounded by \(2^{b_i}\). The case \(b_i=0\) also works. Using ordinary unaligned differences instead would only change the constants.

For a box \(J=\prod_i [u_i,v_i]\) on this parity grid let
\[
 A_J(x)=\sum_y T(y)\bigotimes_i K_{i,[u_i,v_i]}(x_i,y_i),
 \qquad D=\prod_iD_i,\qquad
 L_J=\sum_x\Psi(e_x)\otimes A_J(x).
\]
A partition into boxes gives \(\sum_J L_J=\Psi(T)\otimes I_D\). A box with an anchor \(\lambda\in J\) and a cut \(B\) will be useful if
\[
 d_G(\lambda)=\lambda(B)-c_G(B),\qquad
 \lambda_i=u_i\ (i\in B),\quad \lambda_i=v_i\ (i\notin B).
 \tag{2}
\]
On flattening the physical indices in \(S\) with the auxiliary rows and the others with the columns, place the old labels \(y\) on the row side at \(B\). A rank factorization of \(T\) across \(B\) and the interval estimates give
\[
 D^{-1}\mathop{\mathrm{rank}}\nolimits_S A_J
 \le 2^{|S\triangle B|}\,2^{\lambda(S)-d_G(\lambda)} .
 \tag{3}
\]
Let \(H\) carry an oriented integral bit flow of net outflow \(z\) with
\[
 \sum_v(\lambda_v-z_v)_+\le d_G(\lambda)+\Delta .
 \tag{4}
\]
One may always choose a minimizing \(H\) and a maximum transshipment as in GraphRank. Attach its active matrix units to \(A_J\), with all unused labels pinned to zero. The normalized ranks on cuts \(S\) acquire the factor \(2^{-z(S)}\). The Schur coefficient argument of GraphRank now gives
\[
 \mathop{\mathrm{rank}}\nolimits L_J
 \le D\, 3^N 2^\Delta R_H(\Psi) .
 \tag{5}
\]
Indeed \(\sum_S 2^{|S\triangle B|}=3^N\). For a nonoptimal flow one can replace \(\Delta\) by the actual left side of (4) minus \(d_G(\lambda)\).

One quick bound follows at once. Choose one vertex in each of the \(c\) connected components of \(G\), writing \(I\) for this set. Fix every charge outside \(I\). In each component the maximum over cuts is the maximum of a constant and a line of slope one as the remaining charge varies. Split its range into at most two intervals with a common maximizing cut on each. Taking products yields (2). Thus the constant \(C_N Q(b)\) in (1) may always be replaced by
\[
 2^c3^N\prod_{i\notin I}(b_i+1).
 \tag{6}
\]
This can be smaller for sparse graphs.

## A partition with only one difficult case

Break ties between maximizing cuts by using \(\lambda+\varepsilon\) with tiny positive weights having distinct subset sums and total less than one. This selects a unique cut, still maximizing the integral objective. In the partition argument use \(l\) for a variable grid point and \(\lambda\) for the selected corner of a box.

If the chosen cut \(B\) is nonempty and proper, fix every coordinate except one in \(B\) and one outside. The region where \(B\) wins is an interval product. To see this, \(F(C)=(l+\varepsilon)(C)-c_G(C)\) is supermodular, so it suffices to compare \(B\) with all its strict subsets and strict supersets. Indeed \(F(C)+F(B)\le F(B\cap C)+F(B\cup C)\). The subset constraints involve only \(B\) coordinates and are increasing in them. The superset constraints involve only outside coordinates and are decreasing in them. The resulting box satisfies (2). These cases use at most \(2^N Q(b)\) boxes.

For a winning empty set put \(\alpha=l,\ \sigma=1\). For a winning full set put \(\alpha=-l,\ \sigma=-1\), taking complementary cuts. Both cases say that the empty set wins for the perturbed charges \(\alpha+\sigma\varepsilon\), equivalently
\[
 \alpha(C)\le c_G(C)-\eta\quad (C\ne\varnothing),
 \qquad\eta=[\sigma=1].
 \tag{7}
\]
Assign \(i\) to be the first site of minimum \(\alpha_i\). With every coordinate except \(i\) fixed, its upper endpoint is the following minimum rounded **down** to parity \(b_i\).
\[
 \min\left(
 b_i,\quad \alpha_j-[j<i]\ \ (j\ne i),\quad
 c_G(C)-\eta-\alpha(C\setminus\{i\})\ \ (C\ni i)
 \right).                                                     \tag{8}
\]
The lower endpoint is \(-b_i\). Conditions (7) not involving \(i\) must still hold. Break ties in the unrounded minimum by a fixed order.

Unless the winning option in (8) is \(C=V\), it is independent of some coordinate \(j\ne i\). For a site comparison there is such a third site since \(N\ge3\). Fix all coordinates except \(i,j\). The winner being the specified option, including the tie rule, and (7) off \(i\), impose only interval constraints on \(j\), since each inequality is affine in that coordinate. The upper endpoint for \(i\) stays constant on the resulting interval. This gives a single box when nonempty. Its corner of largest \(\alpha\) coordinates satisfies (2) after undoing the sign change. There are at most \(2N(2^{N-1}+N)Q(b)\) such boxes.

The remaining boxes have only coordinate \(i\) free. Use (8) with \(C=V\) as its upper endpoint in the \(\alpha\) convention. Their anchors \(\lambda\) satisfy
\[
 |\lambda(V)|\le2,\qquad
 d_G(\lambda)=\max(0,\lambda(V)),\qquad
 |\lambda_i|\ge M/(N-1),\quad M=\max_j|\lambda_j| .
 \tag{9}
\]
In fact \(\sigma\lambda(V)\) equals \(-\eta\) or \(-\eta-1\). The minimum component of \(\sigma\lambda\) has magnitude at least \(M/(N-1)\) because the total is nonpositive. This site is a sink for \(\sigma=1\) and a source for \(\sigma=-1\) when \(M>0\). If \(M<4N\), fix all but \(i\) and a second site. The second site has at most \(8N\) possible values, and the total and the other coordinates determine the anchor and the box. This uses at most \(48N^2 Q(b)\) boxes.

## From balanced boxes to a bounded number of paths on each line

For each remaining anchor choose a minimizing \(H\) and a maximum integral transshipment from the positive to the negative parts of \(\lambda\). Remove cycles. Split it into simple positive-to-negative directed paths with integral weights, and also pair the unused positive and negative demands as far as possible by **formal** paths that use no graph edges. At most two units are left unmatched by (9). At most \(K=2N^2\) weighted paths suffice. Indeed in the real flow with its source and sink, each path can exhaust at least one of at most \(\binom N2+2N\) arcs, after merging parallel edges and cancelling antiparallel flow. Pairing unused demands takes at most \(2N\) more paths by exhausting one side at each step.

Some real or formal path with endpoint \(i\) has weight at least \(M/(2NK)\), since \(|\lambda_i|-2\ge M/(2N)\). Assign the anchor to the directed endpoint pair \(p,q\) of one such path, in the direction from positive to negative. Group by this pair, the sign \(\sigma\), the total \(\lambda(V)\), and all other coordinates. These determine \(i\), and define a line parametrized by \(t=\lambda_p>0\), with \(\lambda_q=\mathrm{constant}-t<0\). Distinct boxes on a line have distinct parameters, spaced by at least two. The number of lines is at most \(12Q(b)\).

We cover the anchors on any one line by at most \(K+1+2N^2K\) groups. In a group there is one comparison graph \(H\), one fixed flow satisfying (4) at a reference parameter \(t_0\), and one real or formal path \(p\to q\) of weight \(d\) such that every member has \(t=t_0-\delta\) for some \(0\le\delta\le d\). A reference parameter need not itself belong to the group. For a real path decrease its flow by \(\delta\). The vector \(\lambda-z\) is unchanged. For a formal path keep the flow unchanged and use \(\delta\) less of each of the two unused demands, decreasing the left side of (4) by \(\delta\). Here \(d_G(\lambda)\) is constant on the line.

For the count write \(A=2+\sum_{v\ne p,q}|\lambda_v|\). Start at the largest \(t\) on the line. At least \(t-A\) of its units are paired directly with \(q\), counting both real and formal paths, because at most two units are unmatched and every other sink is included in \(A\). Peel these \(p\to q\) paths one at a time, each time using the whole interval described above, then subtracting the weight of the path before proceeding to the next interval. The reference flow and residual demands remain valid by the preceding calculation, even at intermediate integral parameters off the parity grid. Every remaining parameter is at most \(A\). Now start afresh at the largest uncovered \(t\) and use the path assigned to that anchor. Its weight is at least \(M/(2NK)\ge A/(2N^2K)\) since \(A\le NM\). Remove all covered anchors and repeat. The remaining range has length at most \(A\), so at most \(1+2N^2K\) more groups suffice. Assign interval boundaries only once.

## Packing on a path while the other tables remain arbitrary

Fix one group and put \(R=R_H(\Psi)\). We claim that
\[
 \mathop{\mathrm{rank}}\nolimits\sum_{J\text{ in group}} L_J
 \ \le\ 3 D\,3^N 2^\Delta R .
 \tag{10}
\]
For a formal path this follows at once from (5) with the improvement \(2^{-\delta}\), summed over distinct nonnegative integral \(\delta\). Consider a real path \(P\) with vertex set \(W\), which contains both \(p,q\), hence \(i\). The member with \(\delta=0\), if present, can be paid for individually by (5). Take the remaining distinct positive \(\delta\). For each path edge \(e\), let \(f_e\ge d\) be its initial active bit width. Allow the contraction for \(\delta\) only \(2^{f_e-\delta}\) labels on that edge. All other edges retain the same full label sets across this group. On every path edge these smaller label sets fit disjointly because
\[
 \sum_{\delta\ge1}2^{f_e-\delta}\le 2^{f_e}.
\]
Only the real members of the group are included in this sum.

Use independent indeterminates \(y\) for all tables outside \(W\), and work temporarily over the rational function field in \(y\). Let \(M_\delta(X;y)\) be the output of \(\Psi\) with the narrowed path and arbitrary tables \(X\) on \(W\). For this fixed common \(y\), any linear combination of one such output per \(\delta\) has rank at most \(R\). Indeed put the narrowed label sets in disjoint intervals on every path edge. At each vertex of \(W\) use the indicated tables in the matching intervals, with zeros on mismatches and the scalar placed at one vertex. The path is connected, so all its labels select the same member. All outside tables are unchanged. Vanishing of minors of size \(R+1\) is a polynomial identity over the original infinite field, hence still true on this extension.

Use the successive rank projections of [RankPacking](../../review/RankPacking.md). At each \(\delta\) select the greatest rank \(r_\delta\) possible for \(M_\delta\) on the current domain and range quotient, choose a realizing tuple over the field of rational functions in \(y\), then restrict by its kernel and quotient by its image. We have
\[
 u=\sum_\delta r_\delta\le R .
\]
Indeed induct backwards. In pivot coordinates for the selected output, the lower right block of a combination of later outputs has an invertible minor of the surviving rank. Add a scalar times this combination to the selected output. The determinant on that minor and the pivot has lowest coefficient equal to the product of the two determinants, at degree the size of the smaller block taken from the later combination. This gives the sum of ranks at some scalar. The full linear combination is admissible by the disjoint path labels.

Write \(E(y)\) for a projection onto the final domain and \(F(y)\) for a projection representing the final range quotient in the original spaces. Both \(I-E\) and \(I-F\) have rank at most \(u\), and \(F M_\delta E\) has rank at most \(r_\delta\) identically in the local tables. Use the identity
\[
 M_\delta = F M_\delta E+(I-F)M_\delta+F M_\delta(I-E).
 \tag{11}
\]
The dependence of the projections on the outside variables matters when recovering the original multilinear coefficient. We treat all three terms.

### The first term of (11)

For each site perturb its table by a separate parameter times a chosen elementary entry, and take the coefficient of the product of all parameters. For the outside tables use the **same** generic base \(y\) for all members. For the inside tables one can use separate generic bases. All denominators needed below are nonzero at these symbolic bases. This uses only formal expansion in the perturbations.

A matrix of generic rank at most \(r_\delta\) factors locally into two matrices of inner dimension at most \(r_\delta\) by pivot columns times inverse pivot times pivot rows. The coefficient under discussion therefore splits as a sum over \(S\subseteq V\) of products with the first factor using the chosen elementary labels on \(S\), the second using those elsewhere. This remains true for rational matrices. Contract this coefficient with the corresponding \(A_J\) and the active edge matrix units as in (5), now for the reduced path flow. The cost is at most \(D\,3^N 2^\Delta r_\delta\) after removing edge identities.

To justify removing these identities separately in (11), observe that the projections involve no variables on \(W\). In each of the three terms, the perturbations at **every** path vertex must land in \(M_\delta\). After those coefficients are taken, the path labels occur only through the scalar indicator of equality at the ends of each path edge. Thus contracting them always yields the extra identity on the path auxiliaries. The same assertion on nonpath edges is only needed for the **sum** (11), where it follows from the original network coefficient. Keep the common nonpath auxiliaries, of total dimension \(D_0\), until the end. Accordingly the preceding cost for the first term is \(D_0 D\,3^N 2^\Delta r_\delta\) before removing those common auxiliaries. Summing gives at most \(D_0D\,3^N 2^\Delta R\).

### The two correction terms of (11)

Factor \(I-F=U(y)V(y)\) and \(I-E=U'(y)V'(y)\) with inner dimensions at most \(u\). For the first correction use the two factors \(U\) and \(V M_\delta\). The squarefree coefficient splits over \(S\) with \(S\cap W=\varnothing\). For the second correction use \(F M_\delta U'\) and \(V'\), so that \(W\subseteq S\). In either case, for a fixed \(S\), removing the path equality indicators leaves **the same two coefficient factors for every member**. Indeed the factor carrying \(M_\delta\) receives all path perturbations, eliminating all path base tables by multilinearity. Its remaining physical and nonpath edge labels are common, as are the outside variables, projections and their formal expansions.

Consequently each correction at this \(S\) can be contracted once against \(\sum_J A_J\) and the common matrix units for the nonpath flow. All intervals off \(\{p,q\}\) are the same singletons for these boxes. The sum on the two varying sites is one operator
\[
 \sum_J K_{p,J_p}\otimes K_{q,J_q}.
\]
When both physical labels and both old labels on these sites are on the same side, this operator has normalized rank at most one, regardless of the number of summands, because the other side has only the auxiliary indices of these two sites. This is where the varying interval at \(i\) must lie on the path.

For \(S\cap W=\varnothing\) place **all** old labels on the column side. The normalized rank with the nonpath flow attached is bounded by
\[
 2^{|S|} 2^{\lambda(S)-z(S)}
 \le 4\cdot 2^{|S|}2^\Delta .
\]
For \(W\subseteq S\) place **all** old labels on the row side. The corresponding bound is
\[
 2^{N-|S|} 2^{\lambda(S)-\lambda(V)-z(S)}
 \le 4\cdot 2^{N-|S|}2^\Delta .
\]
Here any member and its reduced flow may be used. The path contributes zero net outflow across these cuts. The inequalities follow from (4) and (9), and the flattened \(T\) has rank at most one when entirely on one side. The two correction terms together thus cost at most
\[
 D_0D\,8\cdot3^{N-|W|}2^\Delta R .
\]
There are at least two path vertices. Including the summed projected costs and the possible initial member, the total multiplier is at most \(2+8/9<3\) times \(3^N\). On the left of (11) the surviving nonpath auxiliaries are identities and can now be removed. This proves (10).

Combining the box counts, the line and group counts, and (5), (10) proves (1). All options in the grouping, including the minimizing comparisons, can be chosen from capacity and charge data alone. The same restricted-grid conclusion as in GraphRank follows by applying its rank average to each comparison graph. In particular the argument also yields a distribution of comparison tests independent of \(\Psi\) and \(T\), by weighting each use of (5) or (10) with its stated bound.

## A matching family

Take \(m=N-1\ge2\) leaves of common even physical width \(b\) and one central vertex of physical width \(B=(m-1)b\). Let \(G\) be a star with edge width \(b\) to each leaf. It can realize every tensor, by copying each leaf index into its edge and placing the entire tensor at the center. Take \(\mathcal H\) to consist of **all** graphs of total edge width at most \(B\).

For any allowed charges, the lesser of the total positive and the total negative amounts is at most \(B\). In fact the side of the sign partition not containing the center either has at most \(m-1\) leaves or else the other side contains only the center. Zero charges can be assigned to either part for this count. Direct edges between opposite signs can route the lesser amount, with total width exactly that amount. Hence \(\min_H d_H(l)=\max(0,l(V))=d_G(l)\), giving \(\Delta=0\).

Consider the distinct profiles
\[
 \lambda_0=-B,\qquad \lambda_j=b-2a_j\quad(1\le j\le m),\qquad
 a_j\ge0,\qquad \sum_j a_j=b/2 ,
\]
where \(a_j\) are integers. Their totals are zero. Take the direct sum of the corresponding bit flattenings from GraphRank. Each is a square of size \(n=2^{(B+mb)/2}\). A generic tensor has full rank on every one, since the product of the corresponding nonzero determinants is nonzero. Even binary tensors give at least half the sum of the full ranks for some tensor. Indeed each flattening of a uniform independent binary tensor has independent uniform binary rows. Any codimension \(c\) subspace contains at most a \(2^{-c}\) fraction of binary vectors by solving for \(c\) pivot coordinates. Each new row therefore raises the rank with conditional probability at least \(1/2\) until all \(n\) rows have been exposed. Sum the expectations over the flattenings. The copying star realizes any of these binary tensors with binary local entries.

For a fixed alternative \(H\), write \(d_j\) for the width of its edge to leaf \(j\) from the center and \(s\) for its total width on leaf-to-leaf edges. At a profile write \(h=d_H(\lambda)\). The cut of all leaves and each singleton imply
\[
 h\ge B-\sum_jd_j\ge s,\qquad
 \lambda_j\le d_j+s+h\le d_j+2h .
\]
The sum of \(\lambda_j-d_j\) over the leaves is nonnegative. Thus \(\sum_j|\lambda_j-d_j|\le4mh\). The total rank on this alternative is bounded by
\[
 n\sum_{\lambda}2^{-d_H(\lambda)}
 \le n\sum_{h\ge0}(8mh+1)^m2^{-h}=O_m(n),
\]
uniformly in \(H\). On \(G\) the binary lower bound is
\[
 \frac n2\binom{b/2+m-1}{m-1}.
\]
The resulting ratio is \(\Omega_N((1+b_*)^{N-2})\). This example uses just a block sum of ordinary bit flattenings. It establishes sharpness of the degree for comparisons with arbitrary families. It does not assert the same degree is necessary for a single alternative or for families produced by a prescribed uncrossing rule.
