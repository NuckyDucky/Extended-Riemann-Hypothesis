# How the cylinder proof uses the tensor lower bound

Start at [RecoveryERH, lines 33–76](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/blob/3e1800be925e99decb6138bd1efc919ddfeb9f48/verification/cylinder-channels/comparison/axis/collision/radix/phase/recovery/RecoveryERH.lean#L33-L76). Read **back from `matrix_obstruction`** to see which finite approximation is impossible. Read **forward through `control_of_matrix`** to see why a zero would violate a prime bound. The hinge is a contradiction in each direction of the argument. An efficient crossing rule would break diagonalization. A world where every price is tree-like would provide just such a rule.

The exact two-way statements here are the equivalence of the two matrix tests, the determinant test for excess, and the final change of variable. This route only needs the implication from obstruction to control. It supplies no converse from control to obstruction.

This is a source map of the [project argument](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/blob/3e1800be925e99decb6138bd1efc919ddfeb9f48/verification/cylinder-channels/comparison/axis/collision/radix/phase/ARGUMENTS.md), checked against the prepared `axis-grid-prepared/src` modules. [The rooted generator](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/blob/3e1800be925e99decb6138bd1efc919ddfeb9f48/verification/cylinder-channels/comparison/axis/collision/radix/phase/rooted/verify_rooted.py) assembles `RootedComparison.lean`, including `AxisPrice.field_price`, `AxisCollision.wins`, `AxisCollision.uniform` and `AxisCofinal.control`. The linked OpenAI math inputs are from revision `0a7d702ba75db81ba09de7600adeefcd637588c1`. This reading did not rerun Lean.

## 1. Make the same reader do two jobs

The [twelve classes](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/blob/3e1800be925e99decb6138bd1efc919ddfeb9f48/verification/cylinder-channels/source/CylinderTwelve.lean) combine four residue classes and three permutation types. Write the class matrix as $M=Q\otimes A_3$. The rows of $A_3$ are $(1,1,-2),(1,-1,0),(1,1,1)$, giving mass, parity and signed trace. The row Gram matrices are $4I$ and $\operatorname{diag}(6,2,3)$ respectively. For row $a$, written as a column $v_a$, put $u_a=m_a v_a/24$ with class size $m_a$ equal to $1,3,2$ respectively. Hence $u_a^T v_b=\delta_{ab}$. Multiplying these pairings letter by letter gives the [word reader](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/blob/3e1800be925e99decb6138bd1efc919ddfeb9f48/verification/cylinder-channels/comparison/axis/collision/radix/phase/rooted/CylinderWire.lean).

At order $k$, use $V_{ih}=(-1/i)^h$ for $1\le i\le k+1$, $0\le h\le k$, and $W=V^{-1}$. The [joint reader](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/blob/3e1800be925e99decb6138bd1efc919ddfeb9f48/verification/cylinder-channels/comparison/axis/collision/radix/phase/recovery/RecoveryJoint.lean) now satisfies

$$
C_{h,b}=V_{:,h}\otimes v_b,\qquad
D_{j,a}=W_{j,:}^{T}\otimes u_a,\qquad
D_{j,a}^T C_{h,b}=\delta_{jh}\delta_{ab}.
$$

These are bilinear contractions. For joint addresses $\alpha,\beta$ put $E_{\alpha\beta}=C_\alpha D_\beta^T$. Multiplying once and closing the trace gives

$$
\operatorname{Re}\operatorname{tr}(E_{\alpha\beta}E_{\delta\gamma})
=(D_\beta^T C_\delta)(D_\gamma^T C_\alpha)
=\mathbf 1_{\alpha=\gamma}\mathbf 1_{\beta=\delta}.
$$

This is the crossing tensor. A second use of the same identity projects two series stored at distinct word addresses onto separate Taylor coefficients in [RecoveryPacket](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/blob/3e1800be925e99decb6138bd1efc919ddfeb9f48/verification/cylinder-channels/comparison/axis/collision/radix/phase/recovery/RecoveryPacket.lean). Encoding two fields in two slots requires no hypothesis about the splitting of any prime.

## 2. State the precise lower bound

A label belongs to $L_w=\{0,\ldots,2^w-1\}$. [RecoveryPrice.Fit](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/blob/3e1800be925e99decb6138bd1efc919ddfeb9f48/verification/cylinder-channels/comparison/axis/collision/radix/phase/recovery/RecoveryPrice.lean) permits **any** injective coding of $L_w$ into joint addresses of any degree and word length. The target on labels is always $Y(a,b,c,d)=\delta_{ac}\delta_{bd}$. In each [rectangular term](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Tensor/Diagonal/PatchCrossing.lean), choose $u_i+v_i\le w$. Four $2^{u_i}\times 2^{v_i}$ tables with entries in $\{0,\pm1\}$ each see just one label. [CylinderShop.around](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/blob/3e1800be925e99decb6138bd1efc919ddfeb9f48/verification/cylinder-channels/comparison/axis/collision/radix/phase/rooted/CylinderShop.lean) gives the contraction

$$
Z_i(a,b,c,d)=\operatorname{tr}\big((T_{i,2}(b)^T T_{i,1}(a))
(T_{i,4}(d)^T T_{i,3}(c))\big).
$$

For natural $A,D$ with $D>0$, put $Q_w=2^{Aw}$ and $L=2^{(A+9)w}$. One list of $r\le2^{\lfloor w/D\rfloor}$ terms with integers $|c_i|\le Q_w L$ must satisfy

$$
\forall(a,b,c,d)\in L_w^4\quad\exists z\in\mathbb Z,\qquad
\left|Y-\frac{\sum_i c_i Z_i}{L}-Q_w z\right|\le Q_w^{-1}.
$$

Only $z$ may depend on the whole input. **`matrix_obstruction` gives one pair $A,D$ and arbitrarily large widths where every such list fails**, simultaneously for every injective code. This is an exponential lower bound on list length under those restrictions. The theorem leaves the exponents existential and makes no general assertion about unrestricted tensor rank.

The [two conversions](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/blob/3e1800be925e99decb6138bd1efc919ddfeb9f48/verification/cylinder-channels/comparison/axis/collision/radix/phase/recovery/RecoveryPrice.lean#L56-L96) preserve every term, coefficient and integer $z$. `forget` uses two different residue letters to encode bits. `join` splits the labels between $k+1=2^{\lfloor w/2\rfloor}$ Taylor indices and $\lceil w/2\rceil$ bits of word. Each preserves $Y$ by injectivity. Thus a fit exists on one side exactly when it exists on the other. The field proof uses `transfer`, the contrapositive of `join` at each failing width.

## 3. Why an eventual fit fails

1. Negate the obstruction. For **every** accuracy and positive rate denominator there would be fits at every sufficiently large width. Apply `forget` and [RootedPrice.local_rule](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/blob/3e1800be925e99decb6138bd1efc919ddfeb9f48/verification/cylinder-channels/comparison/axis/collision/radix/phase/rooted/RootedPrice.lean). Absorb $c_i$ into one table and set the binary exponent to $-(A+9)w$. The port widths stay fixed and the height parameter is $2A+9$. This is OpenAI's crossing rule.
2. [PatchFinish](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Tensor/Diagonal/PatchFinish.lean) turns the crossing rule into local replacements. Panels, open lifts, sparse genus and separators turn these into compression. The intermediate scale estimate supplies [Phase A](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Tensor/Diagonal/PhaseA.lean). The same compression supplies the [recut](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Tensor/Diagonal/PhaseBOutput.lean).
3. Choose **one scale** beyond both thresholds. The [host](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Tensor/Diagonal/HostSimulate.lean) supplies a fast $F$. Compress to $A_1$ and recut to $B$ meeting the host's size and runtime bounds. The host selects an input $x$ where $F(x)=B(x)+1$ in the diagonal test. Each comparison costs at most $1/4$ modulo $2$. Composition would put an odd integer within $1/2$ of zero. [RecoveryERH](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/blob/3e1800be925e99decb6138bd1efc919ddfeb9f48/verification/cylinder-channels/comparison/axis/collision/radix/phase/recovery/RecoveryERH.lean#L33-L56) performs this assembly directly following [OpenAI's Final](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Tensor/Diagonal/Final.lean).

## 4. Turn the lower bound into a plane price

A tensor layout assigns the local information to sites. A price adds on independent products and is monotone under local restrictions. The price $d(i,j)$ of a one-bit equality wire measures the separation of two sites. The [rooted proof](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/blob/3e1800be925e99decb6138bd1efc919ddfeb9f48/verification/cylinder-channels/comparison/axis/collision/radix/phase/rooted/RootedPrice.lean) runs the following implication backwards by contradiction.

1. If every rational price satisfied the tree four-point condition, then
   $d(0,2)+d(1,3)\le\max\{d(0,1)+d(2,3),d(0,3)+d(1,2)\}$.
   `AsymptoticOrder.of_prices` and `buy` give asymptotic span of the crossing by the two uncrossed pairings.
2. `direct` requests masks at rate $1/(2D)$. Once $w\ge2D$ the count fits the floor in the budget. [AxisTables](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/blob/3e1800be925e99decb6138bd1efc919ddfeb9f48/verification/cylinder-channels/comparison/axis/collision/radix/square/AxisTables.lean) groups the two kinds of stock into integer columns $Z_i$ with $|Z_i|\le 2^{2w}$. Every integer test of size at most $2^{(2A+3)w}$ annihilating those columns must annihilate $Y$.
3. [AxisFejer](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/blob/3e1800be925e99decb6138bd1efc919ddfeb9f48/verification/cylinder-channels/comparison/axis/collision/radix/phase/AxisFejer.lean) and [AxisResidue.dyadic](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/blob/3e1800be925e99decb6138bd1efc919ddfeb9f48/verification/cylinder-channels/comparison/axis/collision/radix/phase/AxisResidue.lean) convert that dual test into **one** simultaneous choice of residues modulo $Q_w L$. With $2m=2^{(2A+2)w}$ the number of constraints is $2^{4w}=(2m/Q_w^2)^2$ and $2^{4w}\cdot 3m\cdot 2^{2w}<Q_w L$. These are the size margins for the phase sum. Representatives give the coefficient bound and division by $L$ gives the required tolerance.
4. This would fit all late widths, contradicting `cannot_buy`. Thus `nonTree` gives a rational price violating a four-point inequality. OpenAI's [geodesic construction](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Schanuel/Cube/Geodesic.lean) yields a price with wire distance equal to plane distance. Field extension preserves the metric. The sites describe where information is available. The variable $s$ of the analytic function has a separate role.

## 5. Convert geometry to arithmetic

**From a plane to a height.** `AxisPrice.field_price` uses homogeneous prices, OpenAI's [cube amplification](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Schanuel/Cube/Amplification.lean), and [two tagged tests](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/blob/3e1800be925e99decb6138bd1efc919ddfeb9f48/verification/cylinder-channels/comparison/axis/source/AxisPricePair.lean). The [fixed radius](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/blob/3e1800be925e99decb6138bd1efc919ddfeb9f48/verification/cylinder-channels/comparison/axis/source/AxisPriceRadius.lean#L54-L63) is uniform in tensor dimension. For fixed finite sites $S$, growth parameter $D$ and $\delta>0$, some $A>0$ works for every sufficiently large $n$. If $v$ is nonzero integral and at each archimedean place $\|v-z\|\le e^{-A}$ and $\min(\|v\|,\|z\|)\le e^{nD}$, then $C(z)>C(v)-n\delta$.

For nonzero integral $T$ and finite places $U$, suppose $T^{\otimes n}$ has local replacements with price at most $n(C(T)-\delta)$ and entrywise error at most $e^{na_v}$ at $v\in U$. [AxisPricePatch.individual](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/blob/3e1800be925e99decb6138bd1efc919ddfeb9f48/verification/cylinder-channels/comparison/axis/source/AxisPricePatch.lean#L38-L89) gives, when the first factor is positive,

$$
0\le (n\delta-\operatorname{width}(S)\log |U|)
\left(\operatorname{arch}(T)+\sum_{v\in U}w_v a_v\right)
+2\operatorname{fee}(S)\sum_{v\in U}w_v\max(0,-a_v).
$$

Common arbitrarily large powers force the parenthesized height to be nonnegative. [AxisPriceRelay](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/blob/3e1800be925e99decb6138bd1efc919ddfeb9f48/verification/cylinder-channels/comparison/axis/source/AxisPriceRelay.lean) combines this with integer tensor-power control. OpenAI's [product formula](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Price/ProductFormula.lean) and [descent](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Price/Descent.lean) supply a characteristic-zero price $H$ at the field embedding. Explicitly, for every such tensor, finite $U$ and $\tau>0$, there are local samples $P_v$ with

$$
0\le \sum_{v\in U} w_v\big(P_v(iT)-H(iT)\big)+\tau\operatorname{arch}(T)
$$

at the embedding $i$. A compatible reduction supplies $J_q$ over $\mathbb F_q$.

**From prices to a winning test.** For Galois $K$ of degree $d$, `AxisCollision.wins` fixes a digit prime $q>10^6$ before the scale parameters $P=(J,c)$. Write $b=q^k$, $m=b^J$, $X=m^2b^{100}$. A view $V$ specifies what each site can distinguish. $V^+$ adds low residues at their sites and $n$ outputs at $(1/100,0)$. [Admissibility and gain](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Comparison/Gain.lean) use low budgets $m^2b^{50},m^C$, output log width $m\log(q)/d+C\sqrt{\log m}$ and depth-$m$ spectral passage for every good test with horizontal momentum one. The comparison is

$$
G=\frac{J_q.\operatorname{center}(V^+)-H.\operatorname{center}(V)-\operatorname{charge}(\mathrm{lows})}{n}.
$$

[AxisMirror](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/blob/3e1800be925e99decb6138bd1efc919ddfeb9f48/verification/cylinder-channels/comparison/axis/collision/radix/strip/AxisMirror.lean) bounds the cost of a permuted read by transport and a twist limit. Splitting a bit $x$ with a fresh pad $g$ gives $t=g+1-x$ and $g+1-t=x$. [AxisReflection](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/blob/3e1800be925e99decb6138bd1efc919ddfeb9f48/verification/cylinder-channels/comparison/axis/collision/source/AxisReflection.lean) and the probe argument turn a mirror cost into a marginal cost via convexity. Low pulses and high digits implement the read. [AxisRadix](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/blob/3e1800be925e99decb6138bd1efc919ddfeb9f48/verification/cylinder-channels/comparison/axis/collision/radix/source/AxisRadix.lean) packs two residues as $x+q^m y$. [OrbitContext.from_circuits](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/blob/3e1800be925e99decb6138bd1efc919ddfeb9f48/verification/cylinder-channels/comparison/source/OrbitContext.lean) combines the blocks and cancels their shared read cost. It supplies $C$ **before** the requested gain. Request one more than the [project ceiling](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/blob/3e1800be925e99decb6138bd1efc919ddfeb9f48/verification/cylinder-channels/comparison/source/OrbitPrices.lean)

$$
B=2+\left(\frac{64}{\min(1,c)}+\frac1{50}\right)(1+d(1+\log3)).
$$

This yields an admissible witness with $G>B$ on every sufficiently late scale.

**From a winning test to control.** `AxisCollision.uniform` uses a split auxiliary prime $p$ with $(rm)^2\le\log p\le2(rm)^2$ for a sufficiently large integer $r$. Transfer, conjugation by the inverse direction, reduction and sensor extraction would give $G\le B$ if a schedule could cover the period for at most one extra unit per lane. Thus [AxisBarrier.Locked](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/blob/3e1800be925e99decb6138bd1efc919ddfeb9f48/verification/cylinder-channels/comparison/axis/source/AxisBarrier.lean) holds. [AxisRecurring](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/blob/3e1800be925e99decb6138bd1efc919ddfeb9f48/verification/cylinder-channels/comparison/axis/source/AxisRecurring.lean) first excludes recurring fixed positive surplus using two pools of windows costing at most $18/m$ together. Revisiting a fixed core and bounding the other directions recovers a lower baseline $\log(q)/d-1/m$. A second schedule seeds, enlarges and covers the period for at most one unit under the moving surplus $b/m$. This too contradicts the strict cost bound.

In [AxisSparse.Control](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/blob/3e1800be925e99decb6138bd1efc919ddfeb9f48/verification/cylinder-channels/comparison/axis/collision/source/AxisSparse.lean#L26-L55), for each Galois $K$ there is a prime $q$ such that **for every** $P$, **arbitrarily large** $k$ work for **every** regular scale over $q^k$ and **every** direction $g$. Each such direction has some allowed dilation where its core weight is strictly below $\log(q)/d+b/m$. This is the output of `control_of_matrix`.

## 6. Run the analytic implication from a zero toward the same scale

1. Write $z=2s$, $A(s)=2\pi^{-2s}(2^{2s}-1)$ and $D_K(s)=A(s)^d\zeta_K(2s)$. The [entire model](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/blob/3e1800be925e99decb6138bd1efc919ddfeb9f48/verification/cylinder-channels/comparison/axis/collision/radix/phase/series/SeriesData.lean) is $(2s-1)D_K(s)$ continued across $s=1/2$. Restore the pole before taking orders. For $F\subset K$, $t=[K:F]>1$, [RecoveryChannel](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/blob/3e1800be925e99decb6138bd1efc919ddfeb9f48/verification/cylinder-channels/comparison/axis/collision/radix/phase/recovery/RecoveryChannel.lean) reads the nonidentity layer mean using
   $$
   \frac{\operatorname{ord}_s(D_K/D_F^t)}{d(t-1)}
   =\frac1{t-1}\left(\frac{\operatorname{ord}_z\zeta_K}{d}
   -\frac{\operatorname{ord}_z\zeta_F}{[F:\mathbb Q]}\right).
   $$
   The degree powers cancel, and the nonzero derivative of $2s$ preserves orders. [AxisLayer](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/blob/3e1800be925e99decb6138bd1efc919ddfeb9f48/verification/cylinder-channels/comparison/axis/source/AxisLayer.lean) sums the subgroup fixing $F$, removes the identity and divides by $t-1$. Removing the identity reverses the sign of the upper-field order. In the $s$ variable the prime series is twice the original series evaluated at $2s$, compensating the change in residue. The rational identity channel uses **negative** order. Rational real nonvanishing provides its sign hypothesis. Each higher layer uses the already established lower-field result to set the lower order to zero in $1/2<\Re z<1$.
2. A zero there gives a nonzero residue. Choose $J$ with $1/2+51/(2J+100)<\Re z$. [AxisMean](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/blob/3e1800be925e99decb6138bd1efc919ddfeb9f48/verification/cylinder-channels/comparison/axis/source/AxisMean.lean), [Gaussian approximation](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/blob/3e1800be925e99decb6138bd1efc919ddfeb9f48/verification/cylinder-channels/comparison/axis/source/AxisGaussian.lean) and [interval selection](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/blob/3e1800be925e99decb6138bd1efc919ddfeb9f48/verification/cylinder-channels/comparison/axis/source/AxisColor.lean) give excess in a direction at **some** scale over **every sufficiently late** $q^k$. Excess requires weight at least $\log(q)/d+b/m$ at **every** allowed dilation. The direction can vary with $k$. `AxisSparse.meet` picks a successful power of control beyond this threshold and applies it to exactly that scale and direction.
3. For the degree-24 field over its degree-8 commutator field either turn can be fixed in advance. The residue is the relative order divided by $48$. At $s=1/2$ the quotient has order $2$, giving $1/24$. For the [painted two-turn table](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/blob/3e1800be925e99decb6138bd1efc919ddfeb9f48/verification/cylinder-channels/comparison/source/DeterminantPaintedExact.lean), $N=24((m^2 b^{102})!)^2$ clears the denominators. [CylinderERH.reverse](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/blob/3e1800be925e99decb6138bd1efc919ddfeb9f48/verification/cylinder-channels/comparison/source/CylinderERH.lean) says excess in the inverse turn is equivalent to failure of
   $$
   \log\det T<N\left(\frac{\log q}{24}+\frac b m\right)
   $$
   for every dilation. In fact, if $I(p)$ indicates the selected turn class, the row norm squared is $12$, so the dual projects onto $I(p)$. Each of its two directions gets $I(p)/2$. The [spire reader](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/blob/3e1800be925e99decb6138bd1efc919ddfeb9f48/verification/cylinder-channels/comparison/source/SpireTower.lean) recovers this density from the encoded labels. All sampled primes exceed $23$. The exact counts give
   $$
   \frac{\log\det T}{N}=\sum_{p\ \mathrm{sampled}} I(p)\frac{(p-1)\log p}{2p^2}.
   $$
   Equality fails the test. One passing dilation suffices. [DeterminantScale.exact_scale_pass](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/blob/3e1800be925e99decb6138bd1efc919ddfeb9f48/verification/cylinder-channels/comparison/source/DeterminantScale.lean) gives the general layer version by exact copy counts.
4. [RecoveryTower](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/blob/3e1800be925e99decb6138bd1efc919ddfeb9f48/verification/cylinder-channels/comparison/axis/collision/radix/phase/recovery/RecoveryTower.lean) proceeds from the rationals to degree 8, then degree 24. `checks` converts vanishing orders into two-moment disk records and the exterior condition used by [CylinderCertified](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/blob/3e1800be925e99decb6138bd1efc919ddfeb9f48/verification/cylinder-channels/comparison/source/CylinderCertified.lean). `strip` lifts again to Galois overfields containing the required root and sextic data and descends to arbitrary number fields. `line` includes the right boundary and uses the change $z=2s$ to put all positive-real-part zeros of the entire reading on $\Re s=1/4$.

## 7. Follow either reconstruction to the all-field statement

**Fixed order first.** At $x_n=1-1/n$, $n\ge8$, [PrefixCut](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/blob/3e1800be925e99decb6138bd1efc919ddfeb9f48/verification/cylinder-channels/comparison/axis/collision/radix/phase/prefix/PrefixCut.lean) retains the real Dottie square and $4^n$ conjugate pairs of squares in the power sum, subtracting the entire correction to give $R_n$. Let $I_{K,n}$ be the ideal sum at $2x_n$ for norms below $4^n$. The sample $(R_n/I_{\mathbb Q,n})^d(2x_n-1)I_{K,n}$ has error $O_K(2^{-n})$. At fixed order $j$, [RecoveryMatrix](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/blob/3e1800be925e99decb6138bd1efc919ddfeb9f48/verification/cylinder-channels/comparison/axis/collision/radix/phase/recovery/RecoveryMatrix.lean) applies the final inverse row to indices $n,2n,\ldots,(j+1)n$ and multiplies by $n^j$. The coefficient error is $O_{K,j}(n^j2^{-n}+1/n)$. [RecoverySeries](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/blob/3e1800be925e99decb6138bd1efc919ddfeb9f48/verification/cylinder-channels/comparison/axis/collision/radix/phase/recovery/RecoverySeries.lean) sums the limiting coefficients. An entire fit with the specified accuracy on its own unbounded subsequence gives the same function.

**One growing grid.** [FiniteGridBound](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/blob/3e1800be925e99decb6138bd1efc919ddfeb9f48/verification/cylinder-channels/comparison/axis/collision/radix/phase/grid/FiniteGridBound.lean) uses OpenAI's [inverse Vandermonde estimate](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Shared/Grid/Vandermonde.lean). For degree $k$, choose the first $n\ge k+8$ satisfying

$$
\sum_{j=0}^{k}(j+1)^{4(j+1)+1}e^{j+1} k^j
\left(n^j2^{-n}+\frac1n\right)<2^{-k}.
$$

Order $j$ uses the first $j+1$ entries of the shared list. [FiniteGridLimit.disk](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/blob/3e1800be925e99decb6138bd1efc919ddfeb9f48/verification/cylinder-channels/comparison/axis/collision/radix/phase/grid/FiniteGridLimit.lean) bounds the difference from the **Taylor polynomial** by $L_K2^{-k}$ eventually on $|s-1|\le k$. Convergence to the function also needs the Taylor tail. [GridSeparation](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/blob/3e1800be925e99decb6138bd1efc919ddfeb9f48/verification/cylinder-channels/comparison/axis/collision/radix/phase/grid/estimates/GridSeparation.lean) treats separation on compact sets.

[FiniteGridERH.two_limits](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/blob/3e1800be925e99decb6138bd1efc919ddfeb9f48/verification/cylinder-channels/comparison/axis/collision/radix/phase/grid/FiniteGridERH.lean#L29-L76) identifies both readings. `supplied_line` uses `control_of_matrix matrix_obstruction` and `Recovery.line` directly. `equivalence` proves the grid line statement equivalent to the all-field ERH statement by substituting $s=z/2$ in one direction and using uniqueness of continuation at $z=2s$ in the other. The quantifiers over unbounded powers and increasing grid orders are essential to this conclusion.
