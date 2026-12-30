# Independent review of four-site bounds

These are written derivations. My read-only checks used the release at fe4b594f1b26f1713821b6e79b5ebea09c88bc47, especially `comparison/CylinderRelation.lean`, `width/PrimeOrbRawRank29.lean` and `width/PrimeOrbEnergy29.lean`. No new compilation or dependency audit was run by this reviewer.

## Signed exact columns at the two tight cuts

Put \(N=2^k>1\) and suppose \(u=v=k\). Use any field, with
\[
U_a(t,i)=T_1(a,i,t),\quad V_b(i,s)=T_2(b,i,s),\quad
W_c(s,j)=T_3(c,j,s),\quad Z_d(j,t)=T_4(d,j,t).
\]
Exactness says \(\mathop{\mathrm{tr}}\nolimits(U_a V_b W_c Z_d)=\delta_{ac}\delta_{bd}\).
The trace pairing on \(M_N\) is nondegenerate by matrix units. Thus the \(N^2\) products \(U_a V_b\) and the products \(W_c Z_d\) are dual bases. Cyclicity gives the same for \(Z_d U_a\) and \(V_b W_c\), after exchanging index order. Each individual family is linearly independent.

**No span of a single family contains a rank-one matrix, even after field extension.** For \(X=\sum_a x_a U_a=pq^\top\ne0\), the \(N\) matrices \(X V_b\) are independent by the first product basis. Hence \(q^\top V_b\) form a basis of row vectors. The other cut similarly makes \(Z_d p\) a basis of column vectors. Their outer products \(Z_d X V_b\) form a basis of \(M_N\). Pairing with this basis must be injective on the \(N\)-dimensional span of the \(W_c\), yet its values on \(W_c\) are \(x_c\delta_{bd}\), all on one line. This is impossible. Rotate the argument for each other family. More generally if \(Y=\sum_c y_c W_c\) and \(x\cdot y\ne0\), then the matrices \(X V_b Y\) are independent by pairing with the \(Z_d\). Their ambient image \(X M_N Y\) has dimension \(\mathop{\mathrm{rank}}\nolimits(X)\mathop{\mathrm{rank}}\nolimits(Y)\), hence this product is at least \(N\).

For \(N=2\) the nonzero pencil \(sU_1+tU_2\) has a nonzero singular member over the algebraic closure. Its homogeneous quadratic determinant either vanishes identically or has a projective root. Independence makes that member rank one, a contradiction. Thus **\(k=1\) requires total width at least three over every field** by the two ordinary ranks. The zero-one route attains three. The argument also rules out rational and signed integer width two. The pencil step does not extend to larger \(N\).

## Nonnegative entries at every width

Over the nonnegative reals each adjacent cut factors the identity by square nonnegative matrices. Such inverse matrices have monomial support, since any positive entry in one factor forces the corresponding row of its inverse to vanish off one position. Invertibility then forces one positive entry per row and column.

Consequently the positive tuples, necessarily with \(c=a,d=b\), project bijectively onto \(AB,ST,IJ\). In detail, each used half-cut entry has a unique internal label. Two choices of \(i\) at one \(AB,ST\) incidence could be paired with the same \(j\) and would violate uniqueness of \(IJ\) for \(AD\) in the other cut. The same argument works after rotation. Every positive partial assignment on a half cut extends by the inverse support.

At fixed \(i\) the support therefore factors into partial bijections \((a,t)\) and \((b,s)\) of sizes \(p_i,q_i\) with \(p_iq_i=N\) by the \(IJ\) projection. At fixed \(j\) obtain partial bijections \((a,s)\) and \((b,t)\) of sizes \(r_j,z_j\) with \(r_jz_j=N\). The two rectangles intersect in a single \(AB\) pair for each \(i,j\), and likewise in a single \(ST\) pair. At fixed \(i,a\) there are \(q_i\) choices of \(j\), exactly all \(j\) containing \(a\), so this value is the same for all \(i\) containing \(a\). At fixed \(j,a\) there are \(z_j\) choices of \(i\). Counting the \(N\) tuples above \(a\) gives \(z_j q_i=N\) whenever \(i,j\) meet there. At their common \(t\) the same count gives \(r_j q_i=N\). Hence \(r_j=z_j\) and \(N\) is square. This proves the extra bit necessary at every odd \(k\) for nonnegative tables. Signed tables allow cancellation and require a separate argument.

## Weighted scales with improved list length

The prior `work/grand-rh-publish/verification/cylinder-crossing/CylinderRectangle.lean` and `CylinderScale.lean` already give the rectangular argument and \(6r\le2w+1\) at height \(N^6\), with \(N=2^w,\ w>0\). Here is an improvement using parity and a direct range count.

For integer \(0\le m\le w\), take \(M=2^m\), fix a common \(M\)-subset for \(b,d\), and use \(n=NM\) variables \(g(a,b)\). For each listed column independently impose the cheaper of

* \(4^v\) equations \(\sum_{a,b,i}g(a,b) T_1(a,i,t)T_2(b,i,s)=0\) for all \(s,t\),
* \(M^2 4^u\) equations \(\sum_{a,t}g(a,b) T_1(a,i,t)T_4(d,j,t)=0\) for all \(b,d,i,j\).

Either choice kills the reading summed against \(g\) for every fixed allowed \(c,d\). At any nonzero \(g(a_0,b_0)\), select \(f=g\mathbf 1_{(c,d)=(a_0,b_0)}\), extending by zero. Its target pairing is that nonzero value.

Let \(t\) now denote the sum of these equation counts. Every coefficient is integral of magnitude at most \(N\). With \(H=N^C\), the domain \(\{0,\ldots,H\}^n\) has \((H+1)^n\) points. Each row ranges over at most \(nNH+1\le N^{C+3}+1\) integers by summing absolute interval widths. Thus \((C+3)t\le Cn\), \(C>0\), suffices by pigeonhole, since \((N^C+1)^{C+3}>(N^{C+3}+1)^C\). Subtract two equal images.

For \(m<0\), rotate the square one step and use \(|m|\) in the construction. The target is invariant and \(u,v\) exchange roles. In both orientations the normalized cost of one legal column is at most \(2^{-|2v-w-m|}\), using \(u+v\le w\). Give weight 1 to the \(w\) scales \(-w+1,-w+3,\ldots,w-1\), and weight \(2/3\) at each endpoint \(\pm w\). Each column contributes at most \(4/3\) in total, because
\[
\sum_{i=0}^{w-1}2^{-|2v-2i-1|}
=\tfrac43-\tfrac23(4^{-v}+4^{v-w}).
\]
The endpoint weights supply exactly the missing tails. Some scale has \(t/n\le4r/(3w+4)\). Therefore
\[
4(C+3)r\le C(3w+4)\quad\Longrightarrow\quad \mathrm{Separates}(C,t_{\rm list}).
\]
At \(C=6\) this gives \(6r\le3w+4\). Fixed larger \(C\) allow a coefficient of \(w\) approaching \(3/4\). This estimate still permits only linear lengths for completely arbitrary lists. One saturated column per split already costs at least one in total at every integer scale, because at a center one term costs one and at a midpoint two neighbors each cost one half. Thus choosing a single rectangle by this count alone cannot yield the exponential target.

## Cofinal input

In `../PrimeOrbCofinal29.lean` the fixed \(K,L,H\) precede the cofinal quantifier and the release lemma `failed_patch_by_energy` at line 234 has no extra admissibility hypotheses. For \(J=(4K)^2+1>0\), restrict to successful widths with \(w\ge mJ\) inside the eventual implication. Then \(w/J\ge m\) in natural division. This gives exactly the required frequent tests. `Direct.cannot_buy`, the identity purchase, `Four.of_failure` and `Four.pair` preserve the price type. The local `../PrimeOrbCofinal29-1.log` reports only the three standard axioms for the ten printed declarations. The unconditional control still enters through `Schedule.not_patch`. The implication alone establishes no independent cofinal supplier.
