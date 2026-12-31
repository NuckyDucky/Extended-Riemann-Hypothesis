# A sparse subpopulation in every even long block

Written estimate for the actual inverse coefficients. It combines the winding relations of [Relations](../../dijk/Relations.md), the rational axes of [Compatibility](../../ju/Compatibility.md), and the [two ideal coordinates](Ideals.md). It gives a sufficient condition for discarding a population, with no sign assumptions. The residual one-sided estimate is still needed.

## 1. Statement

Let \(z=(\log Z)^2\ge23\), \(S(d)=\{p>z:v_p(d)=1\}\), and \(\mu_0,\mu_1\) be the mass and signed inverses of [Long](../../../ellipse30/Long.md). A nonzero coefficient in either row has cubefree support and all primes of \(S(d)\) split. For every two distinct split primes above 23 define a cost \(C(p,q)\ge1\) below. The minimum product over perfect matchings of \(S(d)\) is \(C_*(d)\), with the empty matching assigned product 1 and no matching assigned infinity. Set the cost to infinity if a singleton is inert.

For every \(R\ge1\), uniformly in \(R\), for \(i=0,1\),
\[
 \sum_{\substack{d\le Z\\C_*(d)\le R}}|\mu_i(d)|
 \ \le\ R\sqrt Z\, Z^{o(1)}. \tag{1}
\]
Consequently the estimate applies to either long row with any bounded label and any fixed bounded kernel. In particular it applies to the two actual kernels \(K_i\) of Long.md, using their boundedness there. The matchings are chosen after seeing the entire arithmetic population. No density or independence hypothesis on primes occurs.

One may retain only \(C_*(d)>b^{49-\eta}\) in both \(B_i\) of Long.md (5), for each fixed \(0<\eta<49\). The change in \(2(B_0-B_1)\) is \(o(\sqrt Z b^{49})\) uniformly for fixed \(J\), \(m=b^J,\ m^2 b^{98}\le Z\le m^2 b^{102}\), because \(Z^{o(1)}=b^{o(1)}\). This statement is for the coupled sum itself. Any further admissibility conditions in that manuscript are preserved. The two one-sided tests with an unspecified constant \(C'\) therefore imply one another with arbitrarily small fixed additive slack in that constant, after increasing the starting scale.

## 2. The actual pair labels

For every split prime \(p>23\) choose \(\alpha_p=A_p+B_p\omega\). In the principal case take a generator of norm \(p\). In the turn case take \(2a+b\omega\) of norm \(2p\) as above. Write \(\delta_p=N\alpha_p/p\in\{1,2\}\) and
\[
 X_p=|B_p(2A_p+B_p)|,\qquad 4\delta_p p=(2A_p+B_p)^2+23B_p^2.
\]
These positive integers are independent of the available choices of sign and conjugation. In the turn case one uses the fixed norm-two ideal, so only sign is needed. The norm identity gives \(0<X_p\le 2\delta_p p/\sqrt{23}<p\). Indeed a zero factor would force \(\delta_p p\) to be a square or \(p=23\). For each positive \(X\) at most \(8\tau(X)\) primes can have \(X_p=X\), by choosing the two signed factors and \(\delta_p\) in the norm identity.

Put \(g=\gcd(X_p,X_q)\), and
\[
 H(p,q)=\frac{\max(pX_q,qX_p)}{g\sqrt{pq}},\qquad
 J(p,q)=\sqrt{\operatorname{sf}((4p-1)(4q-1))},\qquad
 C(p,q)=\min(H(p,q),J(p,q)).
\]
Here \(\operatorname{sf}\) is the squarefree part modulo squares. This definition of H uses the two integer ratios even for mixed prime types and does not assert a six-vector shell for a mixed pair. Both H and J are at least one. For fixed p the condition \(H\le R\) restricts \(q/p\) to \([R^{-2},R^2]\) and forces the two ratios \(X_q/g\le R\sqrt{q/p}\), \(X_p/g\le R\sqrt{p/q}\).

**Exact relation to Dijk's two turns.** If both primes are turns, the three directions in winding coordinates are the inverse images under \(F(u,v)=2u+v+v\omega\) of
\[
 \alpha_p\bar\alpha_q,\qquad\bar\alpha_p\alpha_q,\qquad
 \bar\alpha_p\bar\alpha_q.
\]
The first two have even coefficients, and the third has odd coefficients by reduction at 2. Each has norm \(4pq\). Reduction modulo \(p,q\) distinguishes the three products by their choices of the two split axes, so they are distinct up to sign. The checked [two_turns](../pair/Pair31.lean) and the parity bijections of Relations give exactly three directions. In particular the signed coefficient of each such product norm \(pq\) is 1.

The absolute cross determinants in winding coordinates opposite directions 1 and 2 are \(pX_q,qX_p\). Indeed multiplication by \(\bar\alpha_p\) has determinant \(2p\), and \(F\) has determinant 2, while \(|\det(\alpha_q,\bar\alpha_q)|=X_q\). The second identity is identical with the labels exchanged. Their gcd is \(g\), since \(p\nmid X_p,\ q\nmid X_q\). It also divides the third determinant. To see this, the third vector has coordinates coprime to \(g\) jointly, because its energy is \(pq\) and both \(p,q\) are prime to \(g\). For a possible factor 2 note that each \(X_p\) here is odd. Thus a linear combination of its two coordinates equals 1 modulo \(g\), and the vector determinant identity implies that the third determinant vanishes modulo \(g\). In fact the third vector is primitive since its energy is odd and squarefree.

It follows that the primitive odd multiplicities are exactly \(pX_q/g,qX_p/g\). The strict triangle inequality gives
\[
 H(p,q) < D(p,q)/\sqrt{pq} < 2H(p,q).
\]
The upper bound follows from the sum of the two odd multiplicities. Hence every matching whose product of the normalized Dijk degrees is at most \(R\) is included. The result also covers mixtures of such pairs and pairs selected by J.

**Relation to Ju.** If \(4p-1=a d^2,\ 4q-1=b e^2\) with \(a,b\) squarefree, then \(J=\sqrt{ab}/\gcd(a,b)\). Thus \(J=1\) exactly when \(a=b\), the common rational-axis criterion from Compatibility for turns. Every family for which each square class has even occupancy admits cost one. This is stronger than merely asking that the product be a square. The criterion here is imposed as a test on the arithmetic labels. It is not a consequence of the abstract existence theorem on compatible systems. Outside the turn case J is simply the indicated integer statistic.

## 3. Proof of (1)

The decisive summability assertion holds for every fixed \(s>1\):
\[
 \sum_{\substack{23<p<q\\p,q\text{ split}}}
    (\sqrt{pq}\, C(p,q))^{-s}<\infty. \tag{2}
\]
The maximum of the two inverse weights is bounded by their sum. For H, fix p, group q by \(g\mid X_p\) and \(v=X_q/g\). The sum is at most
\[
 8\sum_{p} p^{-s}\sum_{g\mid X_p}\sum_{v\ge1} \tau(gv)v^{-s}
 \ \le\ 8\zeta(s)^2\sum_p p^{-s}\tau(X_p)^2<\infty.
\]
Here \(\tau(gv)\le\tau(g)\tau(v)\) and \(\sum_{g\mid X}\tau(g)\le\tau(X)^2\). For every \(t>0\), \(\tau(n)\ll_t n^t\) by bounding \(j+1\le2^j\le p^{tj}\) for large p and taking the finite product of suprema for small p. Use \(2t<s-1\).

For J one has \(\sqrt{pq}\,J\ge de\,\operatorname{lcm}(a,b)/4\). Summing over all positive a,b,d,e bounds this contribution by
\[
 4^s\zeta(s)^2\sum_{r\ge1}\tau(r)^2 r^{-s}<\infty.
\]
Indeed for fixed \(r=\operatorname{lcm}(a,b)\) both entries divide \(r\), and each quadruple determines at most one ordered prime pair.

Take \(\sigma=s/2\in(1/2,1)\). For a supported \(d\) choose a minimizing matching. Apart from its pairs the prime factors consist of a small-prime part and squares of distinct primes larger than z. Since a singleton has inverse magnitude at most two and a square at most one, the nonnegative sum
\[
 \sum_{d:C_*(d)<\infty}\frac{|\mu_i(d)|}{d^\sigma C_*(d)^s}
\]
is bounded by
\[
 \prod_{p\le z}(1+p^{-\sigma})^2
 \prod_{p>z}(1+p^{-2\sigma})
 \prod_{\substack{23<p<q\\p,q\text{ split}}}
    (1+4(\sqrt{pq}\,C(p,q))^{-s}).
\]
Each d is represented by its chosen matching and remaining factors. Permitting non-disjoint choices only increases the product. The last two products are bounded by constants depending on s, by (2). The first has logarithm \(O_\sigma(z^{1-\sigma})=o(\log Z)\) at \(z=(\log Z)^2\), even if all integers are used. Multiply by \(Z^{s/2}R^s\). For \(1\le R\le \sqrt Z\), the excess over \(R\sqrt Z\) is bounded by \(Z^{s-1+o(1)}\) for every fixed \(s>1\) close to one. For \(R>\sqrt Z\) use \(\sum_{d\le Z}\tau(d)\le Z(1+\log Z)\). This proves (1) uniformly. In particular the proof handles arbitrarily many disjoint pairs without a factorial factor.

## 4. Independent checks and limits

The map from the two ordered forms to H in Relations.md is bijective at odd energy by checking exactly one even coordinate. For the determinant argument in that note the norm-16 exception requires checking \(B=\pm1\) as well as \(B=0\) in \((2A+B)^2+23B^2=64\). The would-be square is 41, impossible. The displayed quadratic moves and higher-degree moves use the same capacity argument. When \(P_G<R_G\), the second endpoint forces at least \(R_G-P_G\) spare antipodal pairs. This verifies the only potentially restrictive direction of that argument. The entropy estimate concerns the orientation cut and does not use the signed row weights.

In Compatibility.md the conjugated axis is indeed \(i+j-k\), and the prefix ratio uses right cancellation of the suffix followed by inversion of the prefix. A common centralizer thus follows inductively for all factors. The rational-axis count bounds all such families, with no hypothesis on how turns are distributed. Our J sum relaxes that compatibility quantitatively. Both constructions give constraints on selected populations only. A high minimal matching cost is allowed and appears typical for a single large pair. Formula (1) gives no bound for the high-cost residual. It does not establish the long cancellation inequality.

No analytic prime theorem, zero-location conclusion, tensor estimate, character orthogonality assumption or hypothesis on the prevalence of either label is used in (1). The kernel consequence assumes just the boundedness of the two fixed kernels from Long.md.

## 5. Exact tests

[Test.py](Test.py) enumerates the split labels by the two forms and independently checks their type against Euler's criterion. For both forms it uses \((2ax+y)^2+23y^2=4ap\). The [run](Result.json) includes all 178,503 unordered pairs from 598 split primes in \((23,10000]\). Among them 81,810 are two-turn pairs, all of whose winding determinants and strict degree comparisons passed. There were 138 equal square-class pairs and 6,464 pairs with \(C\le10\). The exact minimum product of squared costs times the product of paired primes was checked against exhaustive enumeration on 1,980 even subsets of sizes 2, 4, 6 and 8 of the first twelve split primes above 23. The sample records at 899 and 8,388,607 list respectively \((pq C^2,D,J^2)\). These are finite tests, with no inference of cancellation in the remaining population.
