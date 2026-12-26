# What eight branches can buy

[Power comparison](SquareLong.md) · [Running energy](Energy.md)

I need to distinguish three choices before comparing the prices. Do the two factors use identical addresses? Are their coefficients a literal word times its conjugate? Which intermediate readings are charged?

With eight branches of unit total gain, distinct paired addresses can give **$1/64$**. Literal conjugation at the same addresses costs at least **$15/512$**. A correlated pair with uniform marginals can give **$1/57$**. A normalized first half-step on at most eight addresses costs at least **$1/8$**. The proofs below use a fixed filter and exact polynomial energies. They concern finite words with freely chosen addresses.

## 1. Baseline and support

Use $G(z)=z-2$, the energy $E$ at $q=1/2$ of [SquareLong](SquareLong.md), and normalized arc measure. Since $|G|^2 K_{1/2}=3$, every finite Laurent polynomial $H$ satisfies
$$
 \frac{E(GH)}{E(G)}=\int |H|^2=\sum_d |H_d|^2=:J(H).
$$
Translating one entire reading by a monomial preserves its price. It may change its overlap with another reading. If $H(1)=1$ and $D$ distinct output addresses are available, Cauchy–Schwarz gives $J(H)\ge1/D$, with equality for equal output weights. A strict price below 2% therefore needs at least **51** addresses. Integer exponents then have span at least 50. Actual power addresses $2^d$ have ratio at least $2^{50}$.

The filter appears **once** in $E(GFF^*)$, where $F^*(z)=\overline{F(z)}$ on the circle. Squaring the entire filtered word gives $E((GF)(GF)^*)/E(G)=\int|G|^2|F|^4$. If the exponents of $F$ occupy one residue class modulo $L\ge2$, this is $5\int|F|^4$ because $|G|^2=5-2(z+z^{-1})$. The factor 5 disappears when comparing with the correspondingly squared baseline $E(GG^*)=15$.

## 2. One pair, three models

Assume $n\ge2$. All words have gain 1 at $z=1$, unless specified otherwise.

**Two independent address scales.** Put $F=(1+z^L+\cdots+z^{(n-1)L})/n$. The product $F(z)F^*(z^n)$, translated by $n(n-1)L$, has the $n^2$ distinct positions $0,L,\ldots,(n^2-1)L$. It attains the optimal $1/n^2$. For $n=8$ the translation is $56L$. The second factor uses the dilated addresses.

**Literal conjugation.** Let $F=\sum_i c_i z^{d_i}$ have at most $n$ distinct exponents. The coefficient at zero of $FF^*$ is $s=\sum |c_i|^2\ge1/n$. Its other coefficients sum to $1-s$ on at most $n(n-1)$ positions. Hence
$$
 J(FF^*)\ge s^2+\frac{(1-s)^2}{n(n-1)}
      \ge r:=\frac{2n-1}{n^3}.
 \tag{1}
$$
The middle expression increases for $s\ge1/n$. Equality requires $c_i=1/n$ and all nonzero ordered differences distinct, the Sidon condition. For example take $d_i=2^i-1,\ 0\le i<n$. In a positive difference $2^i-2^j$, the power of 2 dividing it recovers $j$, then the value recovers $i$. The span of any such input must be at least $n(n-1)/2$. At equal spacing with equal weights the triangular multiplicities instead give
$$
 r_{\rm line}=\frac{2n^2+1}{3n^3}.
$$
For $n=8$ this is $43/512$. The smallest branch counts giving strict price below 2% are 8 for independent scales, 10 for literal Sidon conjugation and 34 for equally spaced uniform conjugation.

**Correlated pairs.** Allow joint weights $W_{ij}$ summing to 1 on the same $n$ input addresses, with output $\sum W_{ij} z^{d_i-d_j}$. At most $M=n^2-n+1$ addresses remain. On a Sidon set take
$$
 W_{ij}=\begin{cases}1/M&i\ne j,\\1/(nM)&i=j.\end{cases}
$$
Each marginal is uniform. The zero bin and all nonzero bins have mass $1/M$, attaining the lower bound. For $n=8$ this is about $1.7544\%$. This matrix has negative eigenvalues on the orthogonal complement of the constant vector. Any positive semidefinite $W$ with $\mathbf1^*W\mathbf1=1$ has ${\rm tr}(W)\ge1/n$, so (1) still applies to it. In particular a positive mixture of literal autocorrelations cannot implement the cheaper coupling.

**Changing the gain.** If only the absolute input weights are specified, $(-1,1,-1,-1,1,1,1,1)/8$ gives literal price $80/4096<2\%$. Its unscaled positive-lag correlations are $1,0,1,-2,-1,0,-1$. But its gain is $1/4$. Restoring unit gain multiplies the autocorrelation price by $4^4$.

## 3. Charging the intermediate readings

Suppose all updates are normalized, the initial baseline is excluded, and prices at distinct steps are added, as for an orthogonal direct sum. All half-step inputs have unit gain and at most n new positions. The following minima apply to products of successive normalized pair factors. In the last two rows I assume either nonnegative output coefficients at each factor and half-step, or separated digit positions so that distinct tuples cannot collide. The separated Sidon case below also allows general complex input words under an explicit marginal condition. Without either restriction I make no product lower-bound claim for the last two rows. The displayed minima are simultaneous. In each row $h$ is the first half-step price and $b$ is the first completed pair price.

| Model | $h$ | $b$ | Sum over every half-step forever at $n=8$ |
|---|---:|---:|---:|
| Independent radix positions | $1/n$ | $1/n^2$ | $1/7$ |
| Arbitrary correlated differences | $1/n$ | $1/M$ | $65/448$ |
| Literal conjugation with Sidon differences | $1/n$ | $r$ | $79/497$ |
| Equally spaced uniform conjugation | $1/n$ | $r_{\rm line}$ | $107/469$ |

After $k-1$ completed pairs, the next two prices are at least $h b^{k-1}$ and $b^k$. With $K$ pairs their sum over all steps is
$$
 (h+b)\frac{1-b^K}{1-b}.
$$
Charging only completed pairs replaces $h+b$ by $b$. For the infinite series the first three rows first fall below 2% at $n=52$ when every half-step is charged. The last row needs $n=85$. Counting only completed pairs, literal Sidon conjugation gives $19/981$ at $n=10$.

For the first two rows the bounds follow from the number of available addresses, $n^2$ or $M$ per completed pair and a factor $n$ for one more half-step. Products of the one-stage optimizers attain the bounds when different digit tuples have distinct positions. For the last two rows a product of nonnegative words has squared mass at least the product of the component squared masses, since merging terms adds nonnegative cross terms. With separated digit positions the squared masses multiply exactly, even for signed coefficients. The one-stage optimizers on these positions attain the bounds.

To separate successive difference digits from $D\subset[0,R]\cap\mathbb Z$, give stage $j$ multiplier $(2R+1)^{j-1}$. Translating each difference by $R$ before applying this multiplier puts it in a radix digit. This also separates the half-steps. A depth $k$ Sidon output occupies $M^k$ distinct addresses in a span of $(2R+1)^k-1$ when $0,R\in D$. By contrast, reusing the very same fixed support with no scale change keeps the span after $k$ completed pairs at most $2Rk$. Even the completed-step prices then sum to infinity by the support bound.

### Why nonproduct words do not beat the literal bound on separated digits

At depth $k$ allow arbitrary complex coefficients $a_\alpha$ of sum 1, indexed by $n^k$ tuples. Write $F_k$ for their polynomial on separated Sidon digits. The function $a\mapsto\int|F_k|^4$ is convex. It is invariant under independently permuting the $n$ labels of each coordinate. Indeed equality of two differences is tested coordinate by coordinate. In each coordinate the two ordered pairs are identical or both diagonal. Averaging over the permutations makes $a$ uniform. Therefore the sharp lower bound remains $r^k$. For nonnegative coefficients arbitrary extra address coincidences can only increase the price compared with the separated model. This last comparison need not hold for signed coefficients.

More generally a positive semidefinite coupling $W$ on the tuples dominates $aa^*$ for $a=W\mathbf1$, by Cauchy–Schwarz and $\mathbf1^*W\mathbf1=1$. Its polynomial on differences dominates $|F_k|^2$ pointwise, giving the same bound. For a half-step write the output as $n$ separated copies $H_j$ on the preceding difference digits. If $\sum_j H_j$ is the preceding normalized positive semidefinite output, then
$$
 \sum_j J(H_j)\ \ge\ \frac1n J\left(\sum_j H_j\right)\ \ge\ r^{k-1}/n .
$$
This specifies the consistency condition on a correlated half-step. Merely requiring total gain 1 without its preceding marginal gives only the address-count bound.

## 4. Adding the readings before taking the norm

These prices depend on translations and overlap. For $K$ readings $H_j$ of gain 1 with union of supports of size $D$,
$$
 \frac{K^2}{D}\le J\left(\sum_{j=1}^K H_j\right)
 \le\left(\sum_{j=1}^K\sqrt{J(H_j)}\right)^2
 \le K\sum_{j=1}^K J(H_j).
$$
Nonnegative coefficients also give the lower bound $\sum J(H_j)$. Disjoint translations attain it if the extra support is paid for.

**Unshifted completed autocorrelations.** On separated Sidon digits the minimum of $J(\sum_{j=1}^K |F_j|^2)$ is
$$
 \sum_{i=1}^K r^i+2\sum_{1\le i<j\le K}r^i n^{-(j-i)}
 \ \longrightarrow\ \frac{r}{1-r}\frac{n+1}{n-1}.
$$
For arbitrary normalized coefficients, simultaneously permute the digits as in section 3. Missing later digits have zero difference and stay zero. The functional $\int(\sum_j|F_j|^2)^2$ is convex in the joint vector of words and invariant under these permutations. Averaging again gives all uniform words. Each later difference has mass $1/n$ at zero, giving the displayed overlaps. The same lower bound holds for positive semidefinite couplings by pointwise domination.

**Ordinary unshifted radix readings.** Let the $j$-th address be $a_1+n a_2+\cdots+n^{j-1}a_j$, with digits $0,\ldots,n-1$. The normalized level weights are marginals of one joint distribution on $K$ digits. Uniform product weights give $J(\sum H_j)=\sum_{j=1}^K(2j-1)n^{-j}$, tending to $(n+1)/(n-1)^2$. For $n\ge3$ the minimum with arbitrary nonnegative joint weights is smaller,
$$
 \min J\left(\sum H_j\right)=\frac1n\sum_{i=0}^{K-1}(n-1)^{-i}
 \longrightarrow\frac{n-1}{n(n-2)} .
$$
Use a uniform first digit and then forbid zero, distributing equally among the other digits. For optimality, let $C_h=\sum_{i=0}^{h-1}(n-1)^{-i}$. A node of mass $p$ with $h$ levels remaining including itself costs at least $C_hp^2$ in its subtree. This is immediate for $h=1$. If the zero child has mass $v$, it shares the node's address. Ignoring its descendants, the induction bound on the disjoint nonzero subtrees gives at least
$$
 (p+v)^2+C_{h-1}(p-v)^2/(n-1).
$$
This is minimized at $v=0$ because $C_{h-1}/(n-1)\le1$. Summing over the first digits proves the result.

Allowing signed joint weights changes this last minimum to $K^2/n^K$. In terminal address order the map from leaf weights to summed output is triangular with positive diagonal. Each leaf contributes to its own address and to no larger prefix address. Every column sums to $K$. Solving for the constant output $K/n^K$ therefore gives signed weights of sum 1 attaining the support bound. This argument does not control their intermediate prices.

## 5. A two-percent example with a retained component

Here I change what I add across stages. This distinction matters even when the same finite energy is used at every stage. Put
$$
 v=(2,2,2,9,9,9,9,8)/50,\qquad
 W_{a+8(7-b)}=v_b/8\quad(0\le a,b<8),\qquad r=1/50 .
$$
The 64 addresses are all distinct. Since $\sum v_b=1$, $\sum v_b^2=4/25=v_7$, I have $W(1)=1$ and $J(W)=W_0=r$. For $U_k=\prod_{j=0}^{k-1}W(z^{64^j})$, radix separation gives $J(U_k)=r^k$, with $U_0=1$. As coefficient vectors with zero padding, the inner product of $U_k,U_{k+1}$ is $J(U_k)W_0=J(U_{k+1})$. Hence the squared distance is the loss of squared norm.

Now let $\alpha=(1+7i)/50$ and $P_k=\alpha+(1-\alpha)U_k$. The real inner product of $\alpha$ and $1-\alpha$ is zero, with squared magnitudes r and $1-r$. The coefficients of $U_k$ are real. Thus
$$
 E(GP_k)=3[r+(1-r)r^k],\qquad
 E(G(P_{k+1}-P_k))=E(GP_k)-E(GP_{k+1}).
$$
Charging just the changes telescopes to $3(1-r)$ over the infinite sequence. Charging every retained prefix instead diverges since each costs at least $3r$. Charging the unmodified completed words $GU_k$ from $k=1$ costs $3r/(1-r)$. These are three different objectives.

The [Lean source](../RecursiveBudget.lean) proves the real coefficient identity, product and one-step laws, the real and imaginary component calculation, telescoping and the finite eight-branch parameters. The [exact verifier](../checks/BudgetTest.py) recomputes the filtered coefficients for $k=0,1,2$, including squared distances between successive retained words. The [receipt](../checks/BudgetTest.json) gives retained prices $3,297/2500,7647/125000$.
