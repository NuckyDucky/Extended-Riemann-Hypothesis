# Polynomial matrix tests on one network

Work over \(\mathbb Q\) with \(n=2^w\) and the crossed target \(X\). Write \(P\) for any homogeneous degree-\(d\) polynomial with values in finite rectangular matrices. Entries and dimensions are unrestricted. The signed legal columns use local ternary tables as in [Menus](../simultaneous/matrix/Menus.md). For \(d\ge1\), put
\[
 B_d(w)=n^{2\lfloor d/2\rfloor}(w+1)^{d\bmod 2}.
\]

**Written result.** For each fixed \(d\), among tests of positive target rank, the best possible universal bound on
\[
 \frac{\mathop{\mathrm{rank}}\nolimits P(X)}{\max_{Y\ \mathrm{legal}}\mathop{\mathrm{rank}}\nolimits P(Y)}
\]
is \(\Theta_d(B_d(w))\) as \(w\to\infty\). This concerns actual diagonal substitution \(P(Y)\). The upper bound holds even with the denominator replaced by the expected rank for a single law independent of \(P\) and \(d\). Take the balanced saturated split with probability \(1/2\), and otherwise choose one of the \(w+1\) saturated splits uniformly. On the chosen split every entry of every table is independent uniform ternary. The lower bound works pointwise and already uses coefficients of magnitude one.

## Upper bound by polarization and packing

Let \(\Phi\) be the symmetric \(d\)-linear polarization of \(P\). Let \(R(j_1,\ldots,j_d)\) be its maximum rank over independent network arguments of saturated splits \((j_i,w-j_i)\), with arbitrary rational tables. Let \(M_j\) denote \(\mathbb E\mathop{\mathrm{rank}}\nolimits P(Y)\) on saturated split \(j\) with uniform ternary tables. Use
\[
 h=\lceil\log_2 d\rceil,\qquad 2h\le w,\qquad h\le j\le w-h .
\]
Inside each edge reserve \(d\) disjoint sets of labels of sizes \(2^{j-h}\) and \(2^{w-j-h}\) respectively. Index the four corresponding local subarrays of slot \(i\) by \(A_i,B_i,C_i,D_i\), using both adjacent sets for that slot. They contain all physical labels. Write \(Y_i\) for the small network on these subarrays alone.

Multiply each of the \(4d\) subarrays by its own independent sign and leave other entries fixed. Average the resulting \(P(Y)\) multiplied by the product of all \(4d\) signs. Each surviving term must use every subarray at least once. There are exactly \(4d\) table factors per monomial, so every subarray is used once and nothing else occurs. Across each edge the selected sets are disjoint, forcing each individual network contraction to stay in one slot throughout the cycle. This proves that the average is exactly
\[
 d!\,\Phi(Y_1,\ldots,Y_d).
\]
Each of the \(2^{4d}\) sign choices preserves the full input law. Rank subadditivity and expectation bound the expected rank of this last matrix by \(2^{4d}M_j\). The four-face finite-grid averaging lemma in [SignedRank](../simultaneous/matrix/SignedRank.md), applied successively to all \(4d\) faces, bounds the arbitrary-rational maximum rank \(S_j\) of \(\Phi\) on these small slots by
\[
 S_j\le(3/2)^{4d}2^{4d}M_j=81^d M_j. \tag{1}
\]
Indeed when the other faces are fixed each entry is linear in that single table, so the one-face factor is \(3/2\). One can also start at a maximizing rational tuple and randomize the faces one after another.

For a larger split \(t\), slicing the two opposite edges of each type into sets fitting one small slot costs at most
\[
 4^{(t-j+h)_++(j-t+h)_+}
\]
summands. Each summand is a smaller network, padded with zero entries if necessary. By multilinearity \(R(j_1,\ldots,j_d)\) is bounded by \(S_j\) times the product of these costs.

### Even degree

At the balanced choice \(j=\lfloor w/2\rfloor\), put \(m=2^{j-h}\). The target \(X\) itself is a sum of \(T=n(n/m^2)\le 2\cdot 4^h n\) networks fitting the small slots. To see this, fix the common letter \(b=d'\) on the second diagonal and partition the alphabet of the other diagonal into blocks of size \(m^2\). Within one block transmit one digit of \(a\) along the path through \(b\), and the other digit along the path through \(d'\). Both paths have capacity \(m\). The far end checks equality with \(c\). These are zero-one local tables. Summing over the blocks and common letters gives \(X\). Symmetry and (1) imply
\[
 \mathop{\mathrm{rank}}\nolimits P(X)\le \binom{T+d-1}d 81^d M_j
 \le T^d\,81^d M_j. \tag{2}
\]
The chosen input law pays at most a factor two for this \(M_j\). This bound also holds at odd degree but loses a factor of order \(n/(w+1)\) there.

### Odd degree

Let \(d=2k+1\). Use the uniform split rank law of [Menus](../simultaneous/matrix/Menus.md), costing \(2025(w+1)\), once in each of the \(d\) linear arguments. The arguments at this stage are independent. Thus
\[
 \mathop{\mathrm{rank}}\nolimits P(X)\le 2025^d
 \sum_{j_1,\ldots,j_d=0}^w R(j_1,\ldots,j_d).
\]
Let \(b\) be the median of a tuple and clamp it to \(j=\max(h,\min(b,w-h))\). The slicing exponent at \(t\) is
\[
 (t-j+h)_++(j-t+h)_+=\max(2h,|t-j|+h)\le 2h+|t-b|.
\]
Therefore this tuple costs at most \(4^{2hd+\sum_i|j_i-b|}81^d M_j\). At fixed \(b\), select the median slot and split the rest into \(k\) below and \(k\) above, with ties allowed. Then
\[
 \sum_{\mathrm{median}=b}4^{\sum_i|j_i-b|}
 \le d\binom{2k}k
  \left(\sum_{t=0}^b4^{b-t}\sum_{u=b}^w4^{u-b}\right)^k
 \le d\binom{2k}k(16/9)^k n^{2k}.
\]
The sum of \(M_j\) over these medians costs at most \((h+1)\sum_{j=0}^w M_j\) if \(w>2h\), and at most \((2h+1)\sum_j M_j\) in all cases. The latter sum without the factor is at most \(2(w+1)\) times the expected rank under the specified law. This proves the odd upper bound with explicit constants.

## Matching obstruction on individual networks

Use the endpoint bit flattenings \(F_0,F_w\) of [RankMethod](../RankMethod.md) and put
\[
 Q(Y)=F_0(Y)\otimes F_w(Y).
\]
At \(X\) the rank is \(n^4\). Each legal network of split \(u,v\) gives rank at most \(4^{u+v}\le n^2\). For \(d=2k\) take \(Q^{\otimes k}\). For \(d=2k+1\) tensor this further with the direct sum of all bit flattenings with weight four at both ends and three in the interior. This last factor has target rank \((3w+5)n^2\) and legal rank at most \(5n^2\) by the geometric sum in the cited note. Thus the rank ratio can reach at least
\[
 n^{2\lfloor d/2\rfloor}(1+3w/5)^{d\bmod 2}.
\]
Only monomials with coefficient one are used. For the vertical stack of \(r\) diagonal readings its rank is bounded by \(r\) times the individual ceiling. Consequently, for a fixed fractional rank threshold and fixed \(d\), the worst-case number of diagonal readings needed is also \(\Theta_d(B_d(w))\). Indeed the reverse bound follows from the common law above and the ordinary one-step restriction to the kernel, since output restrictions preserve homogeneity. For any finite menu, the same iteration and union bound as in [Menus](../simultaneous/matrix/Menus.md) apply with \(K=C_d B_d(w)\).

This sharp loss is specific to the diagonal matrix criterion. The polynomial \(Q\) can have a large rank on a linear combination of readings even if every individual reading has small rank. A scalar polynomial killing individual readings likewise need not yield a linear separator of their span.
