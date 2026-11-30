# Ordered turns and the two places above 73

At a fixed pair $(P,M)$ of the reciprocal lift, I center the two returns at their own fixed points. Thus the $(-,+)$ turn acts by $A(z)=g_L(P+z)-P$, and the $(+,-)$ turn acts by $B(z)=g_{-L}(M+z)-M$. Both maps fix zero and have first derivative $d=-L^2PM$. I apply the letters of a word from first to last and read $F''(0)/F'(0)$ when $d\ne0$. [Derivative calculation](DottieReturnWordCancellation.lean)

If the first and second turns have readings $a$ and $b$, the readings of $AB$ and $BA$ differ by $(a-b)(1-d)$. Exchanging the two longer blocks again multiplies the difference by $1-d^2$. After $r$ such exchanges the difference has a factor $(1-d)^r$. In the padded version used below, both words have the same 35 filler turns between the exchanged blocks, so the successive factors are $1-d^{36\cdot 2^j}$ for $0\le j<r$. [Factorization for words with filler](ReturnWordCancellation.lean)

## What a weight changes

A weight $w>0$ replaces a centered turn $F(z)$ by $F(wz)/w$. Its first derivative at zero stays $d$, and its normalized second derivative becomes $w$ times the old reading. I place the marked turns at positions $36k$, for $0\le k\le r$. Both words use weight $\binom{r}{k}$ there, with the two orders exchanged on alternating positions. All filler turns coincide. The difference of the two readings is

~~~math
(a-b)\sum_{k=0}^{r}(-1)^k\binom{r}{k}d^{36k}
=(a-b)(1-d^{36})^r.
~~~

The word ends at the last marked position, so it has $36r+1$ turns. For $r=3$ the weights are $1,3,3,1$, and the word uses 109 turns. The unweighted padded construction uses $1+36(2^r-1)$ turns, which gives 253 for $r=3$. [Weighted words and exact length](ScaledDottieTurns.lean)

## Prime-place application

For this arithmetic evaluation I set the initial reading difference $a-b$ to one and substitute the two labeled diagonal entries of the matrix for $3+8j$ at the compatible lifts over $73$. The entries reduce to $0$ and $6$ modulo $73$. At the $6$ entry, $6^{36}\equiv1\pmod{73}$, and at the $0$ entry $1-d^{36}$ reduces to one. Lean verifies both word constructions on the compatible matrix modulo $73^r$ for every $r\ge1$. The reading at the entry reducing to $6$ is zero modulo $73^r$, and the other reading is one modulo $73$. [Compatible place calculation](ReturnWordGap73.lean)

The weighted polynomial has degree $36r$ and ordinary absolute value $|1-d^{36}|^r$. The degree of the unweighted padded polynomial is $36(2^r-1)$. At the integral lift $d=3+8j$, the weighted reading still grows with $r$. A bound that applies to the prime classes and windows in the all-field criterion is an open arithmetic input. [Size estimate for the padded words](ReturnWordGap73.lean) · [Exact prime-window premise](../dottie-score/dedekind-mixed-theta/DedekindRelativeTwoCutoffArea.lean#L87)

## One word at 73 and 89

For any list of integer coefficients $c_k$, I give position $k$ weight $|c_k|$ and exchange the two return orders according to its sign. A zero coefficient uses the same turn in both words. The normalized second-derivative difference is the initial difference times $\sum_k c_k d^k$, where $d$ is the common analytic multiplier. In the arithmetic calculation I evaluate the coefficient polynomial at the marked diagonal entries of the quaternion $D=3+8j$. [Polynomial realized by the ordered turns](WeightedWordPolynomials.lean#L61)

I choose the branch where $D$ reduces to $6$ at $73$ and the branch where it reduces to $8$ at $89$. The other reductions are $0$ and $-2$, respectively. The identity $D^2-6D+73=0$ gives
```math
(6-D)(8-D)=-25-8D .
```
Reducing its $r$th power by the same relation gives two integer coefficients at every depth. The two-turn reading is zero modulo $73^r$ and $89^r$ at the chosen places. At each of the other places it is a unit. [Affine reduction](QuaternionTurnProduct.lean#L31) · [Compatible places at every depth](QuaternionTurnProduct.lean#L124)

If the two coefficients are $a,b$, the squared norm of $a+bD$ is $(a+3b)^2+64b^2$. The construction attains $(73\cdot89)^r$. Any nonzero affine reading that vanishes to the same precision at both places has squared norm at least that large. For any finite set of distinct rational primes the same norm divisibility holds whenever the marked local readings vanish to their prescribed orders. [Norm and divisibility proofs](QuaternionTurnProduct.lean) · [Size bound required by the cofinal criterion](../dottie-score/dedekind-mixed-theta/dedekind-relative-prime-area.md#prime-products-through-the-cutoff)

## Reproducibility

Use the [pinned quaternion replay](README.md#reproducibility). The [ordered-word replay output](ordered-turn-words-replay.txt) records the earlier ordered-word proof. The [73 and 89 replay](weighted-word-product-replay.txt) includes the polynomial reading and the common two-turn construction.
