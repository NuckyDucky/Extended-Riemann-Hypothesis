# Weighted limits of the inverse pair

## Source review

The mathematical implications in [Balance](../PrimeOrbBalance29.lean), [Fans](../PrimeOrbFans29.lean), [SquareDegree](../PrimeOrbSquareDegree29.lean) and [Monomial](../../../drafts/orb-phase2-29/PrimeOrbMonomial29.lean.txt) check out over arbitrary fields. This is a source review with no new build. At inspection the two local Balance and Fans logs contained only the shared preflight. I saw no completed local log for SquareDegree or Monomial.

- [Degree29](../../orb-librarian-degree29/OrbDegree29.lean) charges a remaining column by the average reciprocal row degree of its support. The minimum degree uses the original row degree over all columns. Removing the columns hit by a least such active row costs at most one and lowers the column span dimension. This uses no field order or characteristic-zero hypothesis.
- Both pair projections are bijections. For each central label the two incident multiplicities count choices of a pair of neighboring words. The opposite injection allows at most one center for each pair, and the first projection has uniform fibers of size \(n\). This gives all four bounds by \(n^3\). The two reciprocal bounds are exactly the two different reshufflings of the support. All averaging and degree arithmetic are in \(\mathbb Q\), separately from the coefficient fields.
- With \(a,b,c,d\) the degrees of \((i,t),(j,s),(i,s),(j,t)\), the first four positive expressions \(n^2/(ab),n^2/(cd),ac,bd\) have product \(n^4\). Equality of their summed lower and upper bounds forces pointwise equality. Interchanging \(c,d\) then gives \(a^2=n\).
- In [Opposite](../../../drafts/orb-phase2-29/simultaneous/opposite/PrimeOrbOpposite29.lean.txt), the matrix rows of \(K\) are \((i,j)\) and columns \((t,s)\). The inverse \(B\) has these reversed, with its low view indexed \((i,s)\mid(j,t)\). Nonzero monomial entries retain their reciprocal supports under this reversal. The raw equality is over integers first and specializes to any field. For \(n=2^k\), including \(k=0\), the final square identity concerns natural numbers.

## Passing to weight blocks

Suppose \(KB=I\) and the indicated two low ranks are at most \(n\). Put \(u_{ij}=\alpha_i+\beta_j\), \(v_{ts}=\gamma_t+\delta_s\), with weights in any linearly ordered abelian group. Assume \(K_{ij,ts}=0\) when \(u_{ij}<v_{ts}\), and that the two weight multisets agree. The latter follows if there is any perfect matching of equal weights, or if the weight totals agree, since a nonzero determinant term must then use only equalities.

Keep only equal-weight entries in \(K_0\). Sorting weights gives a square block triangular matrix with invertible diagonal blocks. Hence \(B\) has zeros for \(v_{ts}<u_{ij}\) and its equal-weight part is \(B_0=K_0^{-1}\). For the two low views the support inequalities are respectively
\[
 \alpha_i-\gamma_t\ge\delta_s-\beta_j,\qquad
 \delta_s-\alpha_i\ge\beta_j-\gamma_t.
\]
Keeping equality cannot increase either rank. For a rectangular block triangular matrix choose a full-rank square minor in each diagonal block and join them. The resulting minor is block triangular with nonzero determinant. This argument works in finite fields and allows arbitrary repeated weights.

In particular if equality entries comprise exactly a permutation graph, the theorem in Monomial applies immediately. Several successive such limits are allowed, or the weights can be ordered lexicographically. One must distinguish an equality support that *is* a permutation graph from a larger equality support having a unique perfect matching. In the latter case the off-matching entries have not yet been removed by the indicated weights.

## Arbitrary dense blocks in a coarse permutation

Partition each of the four label sets separately into nonempty parts. Suppose \(K\), or the preceding equal-weight limit \(K_0\), has nonzero blocks only on the graph of a bijection between pairs of parts \((i,j)\leftrightarrow(t,s)\). Here \(i,j,t,s\) now denote parts, of respective cardinalities \(a,b,c,d\) at this matched tuple \(x\). Each block \(K_x\) is square invertible by the global invertibility, so \(M=ab=cd\). Its inverse is the corresponding reversed block of \(B\). The blocks can otherwise be arbitrary, even dense and signed.

Let \(r,q\) be the local ranks of the two indicated low views, respectively the \((i,t)\mid(j,s)\) view of \(K_x\) and \((i,s)\mid(j,t)\) view of \(K_x^{-1}\). Let \(P,Q,R,S\) be sums of the masses \(M\) over fibers of the four respective coarse pairs
\[
 (i,t),\qquad(j,s),\qquad(i,s),\qquad(j,t).
\]
All letters may depend on \(x\). Then at **every** matched tuple
\[
 rq=M,\qquad P^2=n r a c,\quad Q^2=n r b d,\quad
 R^2=n q a d,\quad S^2=n q b c. \tag{1}
\]
In particular a single matched tuple of four singleton parts suffices to force square \(n\).

First \(rq\ge M\). Write \(K_{ij,ts}=\sum_{\ell=1}^r X_\ell(i,t)Y_\ell(j,s)\) within the block, and \((K^{-1})_{ts,ij}=\sum_{k=1}^q D_k(i,s)E_k(j,t)\). Multiplying gives the identity. Group its free labels as \((i,j')\mid(j,i')\). Each summand factors over this split and the identity becomes a permutation of rank \(ab\).

For the first low view order the block rows independently of the block columns, using independent exponential clocks with rates \(\sqrt{ac}\) for row \((i,t)\) and \(\sqrt{bd}\) for column \((j,s)\). Select a block if its row is earliest in its column and its column earliest in its row. Its probability is \(M^2/(PQ)\) since \(\sqrt{ac}\sqrt{bd}=M\). For example the earliest-column probability is \(\sqrt{bd}/\sum_{(j,s)}\sqrt{bd}=M/P\), summing over the nonzero blocks of that row. The clock rule follows by integrating the density of the winning clock times the survival probabilities of the others.

Selected blocks have distinct rows and columns. In increasing selected row order, with selected columns arranged in their matched order, all upper off-diagonal blocks vanish because each selected row is first in its column. Joining maximal nonsingular minors yields a lower bound on the full rank by the sum of selected ranks. The expectation and its analogue in the other view give
\[
 \sum_x r M^2/(P Q)\le n,\qquad
 \sum_x q M^2/(R S)\le n.
\]
The random order is external to the field. Equivalently the argument averages finitely many deterministic inequalities.

For fixed \(i\), view the matched tuples there as a simple bipartite graph on \(t,s\). Its edge \((t,s)\) has mass \(cd\). Its row and column masses are \(P,R\), each with total sum \(an\) on the respective vertices. Thus the sum of \(P R\) over edges is at most \((an)^2\). Sum after dividing by \(a\), and rotate to obtain
\[
 \sum_x P R/a,\quad \sum_x Q S/b,\quad
 \sum_x P S/c,\quad \sum_x Q R/d \ \le\ n^3.
\]

Apply AM–GM at each tuple to the four numbers
\[
 \frac{n^2 r M}{P Q},\quad \frac{n^2 q M}{R S},\quad
 \frac{P R}{a M},\quad \frac{Q S}{b M}.
\]
Their product is \(n^4rq/M\ge n^4\). The weighted sum of their sums, with weights \(M\), is at most \(4n^3=4n\sum M\). Thus each equals \(n\). Repeat with the last two replaced by \(P S/(c M),Q R/(d M)\). We obtain \(P Q=n r M,\ R S=n q M,\ P R=n a M,\ Q S=n b M,\ P S=n c M,\ Q R=n d M\), and (1) follows. Moreover every fixed-part fan is complete bipartite on its active vertices, since excluding any edge with positive row and column masses would make one inequality strict.

## Small block obstructions

If \(r=2\) and \(a=c,\ b=d\), an invertible block is a sum of two Kronecker products of square matrices. Each two-dimensional matrix pencil contains an invertible element over the algebraic closure. Here is a proof. A singular pencil \(X+zY\) has a nonzero polynomial kernel vector \(v_0+zv_1+\dots+z^k v_k\) of least degree after clearing denominators. Its coefficients are independent. Indeed \(v_0\ne0\) by minimality. If \(v_l+\sum_{k'<l} c_{k'}v_{k'}=0\) at some \(l\ge1\), multiply the polynomial vector by \(1+\sum_{k'<l}c_{k'}z^{l-k'}\). Its coefficient at \(l\) vanishes. Truncating strictly below \(l\) still gives a kernel vector, a contradiction. Thus the \(k+1\) independent coefficients have combined image under \(X,Y\) of dimension at most \(k\) by the coefficient equations. This shrinks a subspace, contradicting invertibility of the Kronecker sum.

Choose coordinates so that the first pencil is spanned by \(I,Z\), then triangularize \(Z\) over the algebraic closure. These separate basis changes preserve all the relevant ranks. The resulting block upper triangular matrix has invertible square diagonal blocks of size \(b\). Its inverse has the same property. Its exchanged view is block triangular too, with the same diagonal blocks transposed, hence \(q=ab=M\). This contradicts \(rq=M\). Likewise \(q=2\) is impossible if \(a=d,\ b=c\).

**For \(n=2^k\) with odd \(k\), no such coarse permutation can contain even one matched tuple with all four part sizes at most five.** For a direct finite check of (1), loop over \(a,b,c,d\in\{1,\ldots,5\}\) with \(ab=cd\). Loop over \(1\le r\le\min(ac,bd)\) dividing \(ab\), with \(q=ab/r\le\min(ad,bc)\). Keep the cases where \(2rac\) and \(2qad\) are squares. The 23 survivors all have \(r=2,\ a=c,\ b=d\) or \(q=2,\ a=d,\ b=c\). The pencil argument eliminates both alternatives. This includes all grouped permutations of uniform alphabet blocks of sizes 2 and 4, and all mixed sizes through five.
