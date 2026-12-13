# From a zero to a contradiction, twice

A zero can be detected by counting primes. The hard part is that a nonreal zero can give a tiny oscillation whose sign changes. A real leading term needs a separate sign argument. The proof has to find a whole family of places where the oscillation has the right sign, then show that **this same family** would let us do something impossible with finite data.

This guide follows two arguments in order. The [matrix and relative-quotient implementation](rooted/README.md) gives the Lean proof in the Super Zeta coordinate. The [convergent series proof](series/README.md) starts one step earlier, with sums over the actual squared roots and ideal norms. The [finite-prefix proof](prefix/README.md) allows exponentially small error along an unbounded subsequence. The [joint matrix proof](recovery/README.md) gives explicit formulas for reconstructing a function and combines two fields in one array. The [finite grid proof](grid/README.md) replaces the nested limits by a single sequence of polynomials. [Part I](#part-i-the-original-comparison) explains [OpenAI's proof][main]. [Part II](#part-ii-the-super-zeta-and-prime-cylinder-route) follows the Super Zeta observations, the arithmetic cylinder and the field tower in this repository. [The correspondence](#what-has-to-match) explains which arguments can be used directly and where the hypotheses change. The [255-file source index](roles.md) opens the supporting code for the construction of the example. It covers one branch of the proof.

## The comparison on one page

There are two elementary pictures worth keeping in mind.

* If a nonzero integer is divisible by many prime powers, its absolute value has to be large. In logarithms the lower bound is a sum of multiplicities times $\log p$. A tensor version keeps track of **where** data can be copied, which data a calculation already knows and which data it must pay to reveal.
* Hand two people a list and a permutation separately. Ask for the reordered list at a third location. One cannot charge the full price of the list again just because its order changed. The proof estimates the *increase* in cost of revealing the reordered list given all the information already available.

On one side, extra primes would pay for revealing the outputs cheaply. On the other, a carefully chosen family of outputs is provably expensive to reveal. Both sides use the same definition of cost. The contradiction requires a single example satisfying both estimates. Choosing different examples for the two sides would lose the argument.

## Part I. The original comparison

### 1. Turn the zero into a signed prime signal

Let $f_k$ be the entire continuation of $(z-1)\zeta_k(z)$. Reflection sends a hypothetical left-hand strip zero to $1-z$. Take a right-hand zero $\rho$ and embed $k$ in a Galois normal closure $K$. Write $n_K=[K:\mathbb Q]$. For a rational prime $p$ let $\mu_g(p)$ be the sum of normalized place weights over places above $p$ with Frobenius $g$. With the source's convention,

$$
w_g(p)=\mu_g(p)\frac{p-1}{p^2}\log p,\qquad
P_g(z)=\sum_p w_g(p)p^{1-z}.
$$

The series starts in $\Re z>1$. The proof supplies meromorphic readings in $\Re z>1/2$. The notation $r_g(z)$ denotes the residue, zero at regular points. At one the residue is $1/n_K$. The logarithmic derivative gives a **minus** sign for a zero. Restriction of Frobenius to the embedded field gives

$$
\sum_{g\,\mathrm{fixing}\,k}r_g(z)
=-\frac{\mathrm{ord}_z\zeta_k}{[k:\mathbb Q]}.
$$

At $\rho$ the right side is nonzero. This is enough to detect the zero upstairs through prime series. No assertion that $\zeta_K(\rho)=0$ is needed. In the original selection proof, summing *all* the residues at a real point in $(1/2,1)$ gives zero by real nonvanishing over $\mathbb Q$. This provides the sign choice when the leading exponent is real.

Read [the field reduction][primes], [the conventions][dirichlet], [Frobenius restriction][frob] and [the zeta residue calculation][zeta].

### 2. Get a positive excess on a whole band

Write $b=q^k$, $m=b^J$, $X=m^2 b^{100}$, with $q$ a chosen prime. Use a band fundamental for multiplication by $q$ and trim its edges to a core $U$. Its logarithmic length is at least $\log q-1/m^3$. The allowed dilations form a set $H$ of order $\log m$ intervals, each with logarithmic length bounded below. At one scale, excess in direction $g$ means

$$
\forall a\in H,\qquad
\sum_{p:\,ap/X\in U}w_g(p)\ \ge\
\frac{\log q}{n_K}+\frac b m.
$$

Lean calls this `s.Excess g⁻¹`. The inverse is part of the convention. The inequality includes equality.

The explicit formula smooths in log scale. Mellin inversion starts on a line of absolute convergence. Shifting across a **bounded rectangle** gives the main pole, a finite residue sum and controlled boundary errors. For sufficiently large $J$, the original selector takes $\delta=50/(2J+100)$ with $1/2+10\delta<\Re\rho$. A small Gaussian parameter keeps the witness's exponential rate above $-1/2+6\delta$. Among a finite set of exponents choose a leading rate separated from its competitors on an interval. Pairing conjugates gives cosines. A nonzero frequency supplies positive subintervals in bounded gaps. A real leading exponent uses the sign from step 1. Pack the good intervals into $H$.

The smooth excess has room for $2b/m$. A mesh on the logarithmic circle and simultaneous sampling produce the fundamental band and core, spending at most half that margin. The [prime target][target] picks a Galois field before $q$. For each $q$ it supplies a direction and fixed parameters with excess at arbitrarily large scales. See [selection][selection], [rounding][rounding] and [the scale definition][scale].

### 3. Specify exactly what gets priced

A label $e$ in a finite set $E$ chooses a state. A view $V$ says which states a site in the plane can distinguish. A shared label tensor enforces agreement of the local copies. Products combine independent labels. A local restriction permits a change of coordinates using only what is available at the site. A price assigns an additive logarithmic cost to products and is monotone under these operations. The plane here describes where information is held. It is separate from the complex plane of zeta zeros.

Choose a large principal degree-one digit prime, with residue field $\mathbb F_q$, a balanced generator and reductions at successive powers. Write $P_0$ for the characteristic-zero price, $P_q$ for its compatible reduction, $L$ for the lower-cost signals and $y$ for $n>0$ outputs. The final view $V^+$ adds each low residue at its assigned site and the output vector at $(1/100,0)$. The [quantity being compared][gain] is

$$
G=\frac{P_q(V^+)-P_0(V)-\mathrm{charge}(L)}{n}.
$$

The subtraction matters. For instance a copied label supplied at the start belongs in the initial price. The low signals carry their own charge. Gain measures what survives **after** both deductions and division by the number of lanes.

An admissible example has a low-signal budget of $m^2b^{50}$ per lane with polynomial size bounds. The output width is at most $m c_Q+C\sqrt{\log m}$, where $c_Q=\log q/n_K$. A width bound $h$ means that the absolute value at every complex embedding is at most $e^h$. Balancing a generator has a separate additive width allowance. It must pass a universal [spectral test][tag] of depth $m$ at horizontal coordinate one. This test is a rule for propagating information about sums and products. The arithmetic argument later realizes it at finite places.

### 4. Why the price can see arithmetic

A wire asks two sites to agree on a label. Two crossing wires ask four sites in cyclic order for $\mathbf1_{a=c}\mathbf1_{b=d}$. Suppose every price were tree-like, so the cost of the crossing never exceeded the more expensive of the two uncrossed pairings. Asymptotic comparison would buy many copies of that equality test using the other pairings. Grouping the two kinds of copies gives a square of four integer tables with internal bit widths $u+v\le w$.

The [crossing rule][crossing] asks for every accuracy exponent $A$ and positive rate denominator $D$ for at most $2^{\lfloor w/D\rfloor}$ terms at every sufficiently large width. Coefficients and entries have exponential height with a fixed rate. Error must be at most $2^{-Aw}$ modulo $2^{Aw}$ **simultaneously on every input**. Here is why the diagonal argument rules out that combination.

1. Resolve fat crossing strands of a polygon, using the rule at controlled precision. An induction on the strand sizes straightens the patch. Signed cut decoders and clipping handle thin terms and large exponents.
2. Replace disjoint patches inside larger networks. Boundary states, socket balances and a common cost test retain the signed sum. Disk topology bounds the complexity of the resulting maps. Separator certificates cut them into small parts whose local descriptions can be checked.
3. On a large enough scale, the first compression turns a fast host calculation into a bounded multiset of local rules. The second groups executions into jobs and encodes each by rows, giving a smaller such description. Each stage loses at most $1/4$ modulo even integers.
4. The [host][host] is constructed to simulate every eligible small description $B$ with an added one on some input $x$. For the description just obtained, $F(x)=1+B(x)$. But $|F(x)-B(x)-2j|\le1/2$ for some integer $j$. Every odd integer has absolute value at least one. This is the [finite contradiction][diag].

The resulting non-tree configuration leads to a plane price. The [cube argument][cube] controls the cost of a whole family of nearby configurations. Tensor powers amplify a putative fixed discount, grouping repeated words keeps the number of descriptions manageable, and boundary costs are accounted for separately. The arithmetic conclusion is especially useful in [its height form][height]. If a nonzero integral tensor $T$ has, at each selected finite place $v$, approximants to $T^{\otimes n}$ cheaper by $n\eta$ with error at most $e^{na_v}$ along common arbitrarily large powers, then

$$
0\le \mathrm{arch}(T)+\sum_v \mathrm{weight}(v)\,a_v.
$$

A more negative $a_v$ means stronger divisibility. Flexible local prices combine a geometric cost with entry size. Taking a multiplicative lower bound, calibrating on wires and [passing from finite subfields to a global price][descent] gives the compatible prices used on the arithmetic side.

### 5. Why excess would bound the gain

Install tests on a logarithmic net for the low signals. A test has a tent-shaped profile specifying the range and depth of the read. At a place with Frobenius $g$, the reduction of $g(x)$ agrees with the $p$-th power of the reduction of $x$. That turns a read of the translated signal into a rescaled tag. If the finite certificate promised by the universal test failed, increasingly fine resolutions would yield a limiting spectral algebra violating the test. This is the [transfer argument][transfer].

Put the stronger tag $m$ on the core and a tag of one on a disjoint boost band for the identity. The [place sum][places] is exactly $m$ times the core weight plus the boost weight. The excess therefore contributes $m(b/m)=b$ before the subsequent cost estimates. This is where multiplicity first pays. The lower-order errors and the costs of covering the required scales still have to be paid.

Seed the first set of tests with that surplus, propagate to later batches, then cover the required period on a logarithmic mesh. At a split auxiliary prime one can read the vector after reduction. In characteristic zero a shared index lets interpolation cancel the unknown offset. The [decoder][decoder] sums kernels evaluated at $z_i+s_d f(a_i)$ and returns the equality test for the entire word $a$. With enough distinct nonzero $s_d$ this works for **every** offset $z$. The final comparison recovers the output with a bounded surcharge. In [the original implementation][upper] the resulting upper bound is $G\le5$.

### 6. Build an expensive example, one digit at a time

The construction has to manufacture information **that the same admissibility test accepts**. The useful interval in the plane of directions is

$$
\mathcal A=\{P:0<P_0,\ 2P_0\le P_1\le3P_0\},\qquad
M_{\mathcal A}=\int_{\mathcal A}P_0\,d\omega>0.
$$

Here $P_0,P_1$ inside the integral denote coordinates, and $\omega$ is the angular measure used by the code. A profile $F$ agrees with $P_0$ in that sector, is bounded by its positive part and vanishes outside a slightly larger sector. Its mass is its angular integral.

**Read costs.** Break a finite group element into shares with prescribed sum. Specify at which sites each share can be seen. Subtract the cost of the same sharing pattern for zero. A fresh uniform label has cost given by the profile mass times the logarithm of its alphabet size. Data already known there cost zero to read. The [finite read theorem][read] lets the proof interchange different representations of the same profile. For a marginal read in an existing context, interpolation on lifted finite grids compares its increase with the one in a fresh linear model. The [Witt interpolation][witt] builds one kernel for the whole family of linear forms. The extra fixed number of slots disappears after taking powers. This is what licenses the later cancellation of baselines.

**Splitting.** New labels used to split a signal may leak information. For this reason the comparison for an extension must remain valid in every later context. Glue two extensions over their common old label using all compatible pairs. Costs then telescope up to the sum of the two errors. A binary split puts two summands on opposite sides of a wall. Iterating splits across a fan keeps the pieces local while charging for the extension. Read [the fan construction][fan] alongside [the project split](../../source/AxisReflection.lean).

**Mirror.** Take a vector over $\mathbb F_q$ known at one set of sites, and a permutation known at a second set. Reveal the permuted vector at $(-1,1)$. Unfold the plane into two pages glued at the controls. In tensor powers, shuffle the lanes and group words of the same type. Matching the words through the permutation gives a wire comparison. First subtract the permutation's cost to form the twist limit. For the mirror increment subtract the entire base view, including the unpermuted vector. The limit is taken for $(P_q(\mathrm{after})-P_q(\mathrm{base}))/(n\log q)$. Fitting the two pages and comparing widths bounds the increment from below. For sufficiently many lanes the [mirror estimate][mirror] is at least

$$
n\log q\left(\int_{0<P_0<P_1}(P_1-P_0)\,d\omega-\frac5T\right).
$$

Truncating at $P_1=TP_0$ costs at most $4/T$. Passing to large finite lane counts uses the remaining $1/T$. The proof requires $T$ and the holding sets to satisfy the mirror geometry conditions.

**Low digits.** The [digit contract][digit] keeps an observable $o$ and a tagged output $z$ separate. The first needs an expensive residue read. The second must pass at depth $m$ on $P_0=1$ with $1.9\le P_1\le3.1$. Their discrepancy $z-\beta_j o$ modulo $q^N$ must be freely readable on $F$, where $\beta_j$ is the generator at depth $j$. Confusing a tag with ordinary divisibility would skip this condition.

One [implementation][foundation] carries a leading representative $a$ together with $b+\alpha a$. Subtracting $\alpha$ times the leading part recovers $b$. Multiplication runs in both coordinates. A slope constraint selects the part of the product needed at the next degree. In the [two branches][fork] the terms $bv$ and $av$ leave $(b-a)v$ up to error already deep enough in the filtration. Iteration raises the desired signal to a power of $q$, which fixes its residue in $\mathbb F_q$. Supporting lines to a convex profile locate where the discarded parts are deep enough. This is a local statement on the allowed sector.

The probe calculation prices the surviving part. Condition on the input, vary the output profile by a scalar and call the cost $E(t)$. Before a threshold the conditioning pays for the read. Just past it, the read plus the price of completing the permuted vector must pay the mirror cost. The difference of the two bounds is a lower bound on a secant slope. Convexity carries that bound to the required depth $\tau$. After subtracting the conditioning cost, [saturation][saturation] requires

$$
\mathrm{readCost}_q(o\bmod q,\tau F)
\ \ge\ n(\tau M_{\mathcal A}\log q-C/R).
$$

The [secant proof][secant] produces that estimate. The mirror rules out an implausibly cheap completion. The local multiplication analysis explains why a cheap read of the digit would provide precisely that completion.

**High digits.** Put $N=mb^2$ and $m\le j<N$. When $2j<N$ the width allowance above $j c_Q$ is $m(\log R)^C$. Later it is just $(\log R)^C$. Define $r=m^5$ in the first range and $r=N-j+\log m$ in the second. Then $R=r^{20}$ and $\tau=r^{-10}$. The later range needs another way to make the correction.

Write inputs in bits and introduce fresh pads. Cell-to-cell matrix entries have a time difference. Split paths by whether this difference is above or below a speed threshold. In the [window calculation][newton] two successive corrections to a formal matrix exponential eliminate the fast and slow pieces of its error. At equal thresholds the sandwich is the identity. At two thresholds the surviving window can be differentiated by inserting a marked letter. The bit matrix is idempotent. It gives the [Pascal recurrence][template] $f(i+1,j)=f(i,j+1)+f(i,j)$. Working back from the two edges of the triangle recovers the bit with bounded integer coefficients. The resulting error splits into a part of sufficient grade and a part too slow to arrive at the endpoint. A forced pad on every contributing path makes the correction freely readable. Subtract the corrections from $\beta_j o$ after undoing the lane permutations. [The merge][merge] separately verifies the new height, the tag and the freely readable difference.

### 7. Collect the gains without counting a carry twice

Choose a single positive lane count large enough for the finitely many digits. Start the accumulator $w$ at $y$. At depth $j$ track the actual gain together with the hypothetical cost of reading $w$ to that depth. Write $e=\lfloor\sqrt{\log m}\rfloor$. The [required amount per lane][progress] is

$$
(j+e/100)M_{\mathcal A}\log q
-\frac{2(2D+\log q)}{N-j+1}.
$$

On adding one digit, the short exact sequence from residues modulo $q^{j+1}$ to residues modulo $q^j$ isolates the new layer. Conditional on the old residue, the carry can translate the new layer. The triangular estimate bounds how much that translation can hide. The known discrepancy permits replacement of $\beta_j o$ by $z$. Extend the old and new contexts independently and update $w$ to $w+z$. The tag propagates on $w-y$ over this widened sector. The final sharing and carry argument supplies the tag on $y$ at every momentum with horizontal coordinate one. This is [the successor proof][step].

At $N$, the large term of order $N$ pays for reading and sharing the accumulator. The read profile can be chosen with sufficiently small mass outside the desired sector. What makes the gain grow is the reserve of order $\sqrt{\log m}$ after this cancellation. There is room to pay for the final carry, whose log-width allowance grows like $(\log m)^{1/4}$, and any fixed requested gain. [The construction][lower] chooses a size constant $C$ first, then works for every requested gain at sufficiently late scales.

### 8. Make the estimates collide

Choose the field furnished by the zero, then a digit prime with $q>10^6$. Choose the direction and scale parameters, then the compatible prices. The construction supplies $C$ before a requested gain is fixed. The arithmetic side gives a cap $B$ at that $C$. Request $R>B$. On one of the arbitrarily late excess scales **both** eventual estimates hold. Apply them to the same configuration. This gives $R\le G\le B<R$. See the [short final proof][finish].

## Part II. The Super Zeta and prime cylinder route

The [phase proof](README.md) uses the root observations for the reader and the field zetas for orders. [RootedERH](rooted/RootedERH.lean) takes the next step. It uses the corrected root function, a relative quotient and the product of cylinder matrices inside the proof. Follow the same variable through the six steps below.

### 1. Begin with roots, and keep the correction

Take the distinguished real solution $d=\cos d$ in $(0,\pi/2)$. The [unit spectrum][roots] lists the real square and the conjugate pairs of squares from the nonreal quartets. For $1/2<\Re s<1$ the series over these actual squared roots $\lambda_j$ converges to the continued reading $S(s)$. If $E(s)$ denotes its entire correction, put

$$
A(s)=2\pi^{-2s}(2^{2s}-1),\qquad
D_{\mathbb Q}(s)=S(s)-E(s)=A(s)\zeta(2s).
$$

We use continuation when $0<\Re s<1/2$. The factor $A(s)$ is nonzero there. The [multiplicity calculation][multiplicity] uses the nonzero derivative of $s\mapsto2s$ to preserve the order. Thus a contact $S(s)=E(s)$ of order $h$ corresponds to a zero of exactly that order at $z=2s$. The critical line becomes $\Re s=1/4$. The pole lies at $s=1/2$.

How much of that function must we know? [SeriesData](series/SeriesData.lean) starts with convergent sums. In the same strip, count integral ideals by norm, $I_K(s)=\sum_{m\ge1}a_K(m)m^{-2s}$. With $n_K=[K:\mathbb Q]$, form

$$
V_K(s)=\left(\frac{S(s)-E(s)}{I_{\mathbb Q}(s)}\right)^{n_K}(2s-1)I_K(s).
$$

For the rationals this is $(2s-1)(S(s)-E(s))$. The root sum theorem gives the ratio $A(s)$ because $I_{\mathbb Q}(s)=\zeta(2s)\ne0$ in this strip. The continuation of $(z-1)\zeta_K(z)$ at $z=2s$, multiplied by $A(s)^{n_K}$, therefore furnishes an entire function with these values. Even agreement at points accumulating at $1/2$ from the right determines it uniquely. The identity theorem applies to the entire difference after the pole has been removed. [The sample theorem](series/SeriesTower.lean) allows any finite accumulation point, and each candidate can have its own set of samples.

We can replace exact agreement with a quantitative test. At $x_n=1-1/n$ take the first $4^n$ conjugate pairs, the real square and the given correction. Truncate both ideal sums to norms below $4^n$. Call the resulting expression $V_{K,n}$. For $n\ge8$ both tails gain at least half a power beyond a summable majorant, yielding the factor $(4^n)^{-1/2}=2^{-n}$. Since the rational denominator tends to a nonzero limit, the entire model differs from these readings by $O_K(2^{-n})$ eventually.

Suppose another entire function fits within $C2^{-n}$ for unboundedly many $n$. If its difference from the model has finite order $k$ at $1$, its magnitude at $x_n$ is at least a positive constant times $n^{-k}$ eventually. Multiplying by $n^k$ on the good indices gives a contradiction. Thus the functions agree. [The finite calculation](prefix/README.md) states exactly which terms are needed and which error constants are known.

[RecoveryMatrix](recovery/RecoveryMatrix.lean) gives an explicit way to read the Taylor coefficients. Fix $k$. Let $V_{ij}=(-1/i)^j$ for $1\le i\le k+1$ and $0\le j\le k$. Apply the last row of $W=V^{-1}$ to $V_{K,n},V_{K,2n},\ldots,V_{K,(k+1)n}$ and multiply by $n^k$. This returns exactly the leading coefficient for a polynomial of degree at most $k$ in $s-1$. For an entire function the discarded terms after scaling are $O(1/n)$ per input and the sample errors are $O_K(n^k2^{-n})$. For fixed $k$ both vanish. Take [the resulting Taylor sum](recovery/RecoverySeries.lean) at any complex point. Its value is the same entire function as above.

There is a way to use **one sample list at each stage**. Apply [OpenAI's inverse matrix estimate][vandermonde] to the points $-1/i$. Among the first $j+1$ points their mutual distances are at least $(j+1)^{-2}$. Consequently an inverse row has absolute sum at most $B_j=(j+1)^{4(j+1)+1}e^{j+1}$. Both parts use the same interpolation identity. The price comparison uses it on a product grid for the marginal cost of a read. The sampling argument uses the bound on the inverse at our particular nodes. [Both proof paths](grid/evidence/build.json) reach the same Lean theorem.

For degree $k$ choose the first integer $n\ge k+8$ with

$$
\sum_{j=0}^k B_j\, k^j \left(n^j 2^{-n}+\frac{1}{n}\right)<2^{-k}.
$$

Such an $n$ exists because $k$ is fixed while the sample spacing is chosen. For each $j\le k$ apply its own last row to the first $j+1$ values in that list. The polynomial with these coefficients in powers of $s-1$ is within $L_K 2^{-k}$ of the degree-$k$ Taylor polynomial **everywhere** on $|s-1|\le k$, eventually. Taylor convergence at each point proves [the single limit](grid/FiniteGridLimit.lean). On any fixed disk [a separate estimate](grid/estimates/PacketDisk.lean) also pays for the Taylor tail. One array suffices for both field functions there. The sampling indices do not depend on the field.

There is a [criterion using just these polynomials](grid/README.md#a-criterion-stated-entirely-with-the-polynomials). On each nonempty compact subset of $\Re s>0$ disjoint from $\Re s=1/4$, their moduli must stay above one positive constant for all sufficiently late stages. Uniform approximation gives this from the minimum modulus of the field function. Conversely a single point is compact. This makes the criterion equivalent to the all-field conclusion.

The roots also provide a clock. The [neutral return](../../../../source/SpireCalibration.lean) has multiplier one and log pitch $\sin d$. Reconstruct $d$ in the limit from two sums of arbitrarily ordered, commonly scaled nonreal observations. Use that estimate to set a frequency for twelve slots. At the ideal phase the discrete Fourier response of a slot is one there and zero elsewhere. Threshold its real part at $1/2$. With finitely many tests, continuity gives [one sufficiently late observation count](../../../../source/SpireProjection.lean) that decodes every slot, even with errors tending to zero.

### 2. Identify the field reading that has the required residue

For a field of degree $n_K$ write the following in the same coordinate, giving each degree one copy of the known factor,

$$
D_K(s)=A(s)^{n_K}\zeta_K(2s).
$$

In the series proof this is the [unique function selected by the data](series/SeriesData.lean) divided by $2s-1$, with the [relative order](series/SeriesChannel.lean) taken on a punctured neighborhood. This normalization extends the corrected rational reading. It uses the Dedekind continuation as field input. The rational root list alone has not supplied the splitting of primes in every field.

For an embedding $k\hookrightarrow K$ with $K$ Galois over the rationals, let $t=[K:k]$ and $L$ be the nonidentity automorphisms fixing $k$. For $t>1$ there are $t-1$ of them. Form the **relative reading**

$$
U_{K/k}(s)=\frac{D_K(s)}{D_k(s)^t}.
$$

The powers of $A$ cancel because $n_K=tn_k$. Take meromorphic orders, including when both numerator and denominator vanish. The residue of the mean of the nonidentity directions, evaluated at $z=2s$, is

$$
\frac{\mathrm{ord}_s U_{K/k}}{n_K(t-1)}
=\frac{1}{t-1}
\left(\frac{\mathrm{ord}_{2s}\zeta_K}{n_K}
-\frac{\mathrm{ord}_{2s}\zeta_k}{n_k}\right).
$$

To see the sign, take the sum over all automorphisms fixing the subfield and remove the identity term. Each sum has the minus sign from Part I. The subtraction reverses the upper-field sign. [The layer proof](../../../../source/OrbitAnalyticTurn.lean) computes that difference directly. [The mean proof](../../../source/AxisLayer.lean) checks the cardinality and boundary pole. In the $s$ variable the prime series with this residue is **twice** the old series evaluated at $2s$. Without the two its residue would be halved.

For the degree-eight base $B$ and degree-24 top $K$, $t=3$. The quotient is $D_K/D_B^3$. At a right-hand zero of order $h$ upstairs with no zero below, the reading is $h/48$. At $s=1/2$ the numerator has order $-1$ and the denominator order $-3$, so the residue is $2/48=1/24$. Both nonidentity turns have the same prime weight in this extension. Either one works. In a larger group the mean suffices.

### 3. Recover the correct prime weight, including its normalization

The arithmetic input assigns each eligible prime one of four residue slots and one of three kinds. The [matrix](../../../../../source/CylinderTwelve.lean) joins the residue table $Q$ with

$$
A_3=\begin{pmatrix}1&1&-2\\1&-1&0\\1&1&1\end{pmatrix},
\qquad M=Q\otimes A_3.
$$

Each row of $A_3$ contains mass, permutation parity and signed trace. The Gram diagonals are $4$ for $Q$ and $(6,2,3)$ for $A_3$. With class sizes $m_i=1,3,2$ this gives

$$
\frac{\langle M_i,M_j\rangle}{24}=\frac{\mathbf1_{i=j}}{m_i}.
$$

For a turn the squared row length is $12$. Multiplying its reading by $2/24$ returns exactly one on the selected turn class. For one specified Frobenius direction, divide the class indicator by two. This gives the correct weight for that direction, and avoids charging both turns to one place. The [spire decoder](../../../../source/SpireTower.lean) restores the original density for every allowed choice of places. The encoder receives the arithmetic label as input.

The [joint reader](recovery/RecoveryJoint.lean) pairs the inverse Vandermonde row with the class dual $m_a M_a/24$. Label two distinct turns $p,q$. For a relative extension store the $i$-th input row as $V_{K,in}M_p+V_{k,in}M_q$, here writing $k$ for the base field. The two [packet projections](recovery/RecoveryPacket.lean) recover the two separate coefficient readings exactly at finite precision in the truncation index. The [quotient proof](recovery/RecoveryChannel.lean) uses these recovered series on top and bottom. The turn labels are addresses assigned to the input series. Prime classification enters separately in the determinant.

The [prime-power sieve](../../../../../source/CylinderPrimePowerInversion.lean) answers a separate bookkeeping question. Subtract the even and triple contributions, add back their sixth-power overlap and keep exponents coprime to six. Möbius inversion over the remaining divisors isolates exponent one. This is useful when starting from Euler coefficients. The phase and quotient proofs start the analytic comparison with the degree-one prime series already supplied by the zeta lemmas.

### 4. Convert a surviving zero into a matrix failure

First establish the rational case. Its identity direction has residue $-\mathrm{ord}\,\zeta$. The real-axis sign condition follows from rational real nonvanishing. In every subsequent layer the lower field has already been cleared. Its normalized order vanishes in $1/2<\Re z<1$. Thus the mean has nonnegative real residues on the real interval, and a hypothetical upper zero gives a nonzero residue.

[AxisMean](../../../source/AxisMean.lean) uses one Gaussian contour for this mean. Choose $J$ with $1/2+51/(2J+100)<\Re z$. The margin makes the leading exponential dominate the approximation errors. [Polynomial approximations](../../../source/AxisGaussian.lean) let [the interval selection](../../../source/AxisColor.lean) keep one direction positive across sufficiently many intervals. The selected direction may depend on the power $k$. Rounding gives **some** scale with excess at **every sufficiently late** power $q^k$.

For the twelfth-root sextic field, choose the arithmetic painting and a dilation. Every prime in the sample exceeds 23. A common precision $N_s$ clears all required denominators across the scale. In particular the [two rounded counts agree](../../../../source/DeterminantPaintedExact.lean). The logarithm of the product of prime powers is exactly the sum of its exponents times $\log p$. This gives the [determinant test](../../../../source/CylinderERH.lean) for the two-turn table $T$,

$$
\log\det T < N_s\left(\frac{\log q}{24}+\frac b m\right).
$$

For either turn, excess is equivalent to **failure of this strict inequality for every allowed dilation**. A single passing dilation on that same scale gives the contradiction. For general layers, [the exact copy counts](../../../../source/DeterminantScale.lean) do the same job with denominator $n_K$.

### 5. Supply the opposite inequality

The arithmetic labels determine the quantity that must be controlled. To bound it we reuse the information comparison of Part I. The [matrix calculation](rooted/CylinderWire.lean) also supplies the target of the crossing argument. For one class let $v_i=M_i$ and $u_i=m_i M_i/24$, viewed as columns. For words take the products over their letters. The equality $u_x^T v_y=\mathbf 1_{x=y}$ gives matrix units $E_{ab}=v_a u_b^T$. In the cyclic input order $a,b,c,d$,

$$
\mathrm{tr}(E_{ab}E_{dc})=\mathbf1_{a=c}\mathbf1_{b=d}.
$$

The [joint construction](recovery/RecoveryPrice.lean) also allows a coefficient index alongside each word in the four-input test. Pair a column of $V$ with a cylinder word and the corresponding row of $W$ with its dual. The very same factorization used to separate the fields gives $\mathbf1_{j=h}\mathbf1_{a=b}$ on joint labels. The trace of a product of two joint matrix units thus tests equality of the two opposite pairs. Split $w$ bits between $\lfloor w/2\rfloor$ bits for the coefficient index and the rest for the turn word. Conversely any injective joint code gives the original target on the input labels. The competitor lists work in both directions without changing a numerator, a denominator or an error.

For the finite grid the two series use the same $n$ and the same $k+1$ sample positions. At order $j$ the reader restricts the array to its first $j+1$ rows. This recovers both polynomials without another sample. The matrix proof needs the equality of the two readings in the limit. The [uniform estimate](grid/README.md#two-functions-from-one-array) gives additional control on their values at finite stages.

The [competitors](rooted/CylinderShop.lean) have the form $\mathrm{tr}((T_2^T T_1)(T_4^T T_3))$, with total internal bit width at most $w$. If an injective coding allowed a uniformly accurate list of these products within the [specified budget](rooted/RootedPrice.lean) at all late widths for every accuracy and rate, each list would give the local rule of Part I. Applying both compression phases to the same host gives the odd-integer contradiction. In the reverse direction, two different residue slots of a turn already encode the two values of a bit. See the [full two-way calculation](rooted/README.md#what-cannot-be-bought).

* **From equality to price.** Keep the [integer mask tables](../square/AxisTables.lean). An integer test annihilating every column must annihilate the crossing target. The finite [phase sum](AxisFejer.lean) gives one residue vector for *all* entries at once. [AxisResidue](AxisResidue.lean) converts it to precision $2^{-Aw}$ modulo $2^{Aw}$. This would give the forbidden crossing rule under the tree assumption. The [price construction](../../../source/AxisPricePair.lean) uses tagged pairs to reach the [fixed-radius estimate](../../../source/AxisPriceRadius.lean) and then the [height inequality](../../../source/AxisPricePatch.lean). The cube, diagonal and local-to-global arguments from Part I remain inputs.
* **From mirror to digit.** For a finite family of sites moving along complete lines at bounded distance from a common moving center, the price $W(t)$ is uniformly bounded above by a sum of radii. Convexity gives $W(v)\le(1-\lambda)W(u)+\lambda W(u+(v-u)/\lambda)$. Let $\lambda$ tend to zero and reverse $u,v$. The [exact transport](../strip/AxisTranslation.lean) places a mixed configuration on the measured page. [The mirror proof](../strip/AxisMirror.lean) combines this with fitting and the twist limit. For the split, one bit $x$ and a fresh $g$ give $t=g+1-x$ and $g+(1-t)=x$. The [cost estimate](../../source/AxisReflectionScalar.lean) is needed as well as the identity. The fan, local pulse and high-digit window then implement the requirements of step 6.
* **From digits to a witness.** [Pack two residues](../source/AxisRadix.lean) as $x+q^m y$ before lifting. Reduction at $m$ gives $x$ and full reduction recovers the pair. For example $q=5,m=2,e=1,x=17,y=3$ gives $92$, with $92\bmod25=17$ and $\lfloor92/25\rfloor=3$. This example illustrates the encoding only. [AxisLedger](../source/AxisLedger.lean) initializes the independent blocks at the same anchors. [OrbitContext](../../../../source/OrbitContext.lean) adds the digits and cancels the common read cost. It supplies a witness beating the [project ceiling](../../../../source/OrbitPrices.lean) by at least one.
* **From a witness to control.** Fix a field, scale parameters and size budget. The period bound and large-scale threshold can be chosen before the compatible prices. In the presence of a winning witness, a sensor schedule covering the required period must cost **more than one** extra unit per lane. Otherwise conjugating the outputs, reducing at a split auxiliary prime and extracting the copies would put $G$ below or at the ceiling.

There are two uses of [the scheduling argument](../../../source/AxisRecurring.lean). First, a fixed recurring surplus would pay for two sets of windows with total extra cost at most $18/m$. The last mesh has $m^3$ positions, each costing at most $9\exp(-4\log m)$, hence $9/m$. This rules out recurrence for every fixed positive surplus. By thickening and [restoring the core](../../../source/AxisInterior.lean) at late powers one gets upper bounds for each direction. Total mass and the bounds for the other directions then [recover a lower baseline](../../../source/AxisControl.lean) for any chosen direction.

Second, use that baseline for the much smaller moving surplus $b/m$. Seed an initial group of windows, enlarge it and finally cover the period. The seed, middle stage and tail together cost at most one at sufficiently large scales. This contradicts the strict cost bound. The argument supplies **every** direction on **every** scale for an unbounded set of powers.

### 6. Put both readings at the same power and descend

[AxisSparse](../../source/AxisSparse.lean) makes the quantifiers visible. A zero would produce some failing scale for every $k\ge k_0$. Control supplies arbitrarily large $k$ for which all scales pass. Choose such a $k\ge k_0$ and use the very scale selected by the zero. Two unrelated infinite subsequences would not justify this step.

Apply this first over $\mathbb Q$, then over the degree-eight field, then to a fixed turn in the degree-24 field. The resulting order statement supplies the finite [two-moment grid and its exterior condition](../../../../source/CylinderCertified.lean). For an arbitrary number field, pass to a Galois overfield containing the distinguished cylinder field, use the relative mean there and apply the field descent. Reflection handles the left half of the strip. Nonvanishing at and to the right of one is checked separately for the entire pole-removed continuation. [RootedTower](rooted/RootedTower.lean) proves both directions between the quarter-line property in the half-strip and the repository's all-field statement.

## What has to match

| What the original argument uses | What supplies it in this project | What must be preserved |
|---|---|---|
| A nonzero Frobenius residue | A normalized difference of two field orders | Sign on the real interval, multiplicity, pole at one |
| A persistent prime excess | Selection on a mean followed by a common direction on a band | One direction across the band, allowed to vary with scale |
| A prime sum on a core | Observed turn density and integral determinant exponents | Same primes and dilation, exact rounding, strict pass |
| Two opposite equality tests | Four-site target and integer mask tables | Input order, total internal width and uniform modular error |
| Non-tree price and arithmetic compatibility | Finite phase selection, comparison on pairs and local-to-global prices | One compatible price pair on the actual example |
| Expensive permuted read | Transport of width, mirror bound and saturation | Increment after paying for existing information |
| Full digit and carry | Packed residue, low pulse, high clock and step invariant | Tag, free discrepancy, height and positive reserve after costs |
| Eventual upper bound under excess | A covering schedule would cost both more than one and at most one | All estimates on the same witness |
| Contradiction in one normal closure | Rational base, relative layers, distinguished tower and descent | Arbitrary final field |

### What the 255 modules contribute

The six rows partition the [indexed files](roles.md) on the construction side of the phase trace. Shared files are counted once.

| Files | Job | What would be missing if omitted |
|---:|---|---|
| 67 | Pulse, probes, tangent and secant | The lower bound on reading a residue after conditioning |
| 48 | Clock and high digits | A correction that satisfies the late width bound and can be removed for free |
| 29 | Shared digit arguments | Split and extension costs that stay valid after later reads |
| 49 | Prices | Arithmetic compatibility, including height and descent |
| 20 | Assembly | Passing a gain through the next residue layer even in the presence of a carry |
| 42 | Other shared inputs | Profiles, baseline reads, balance, reductions and common signal definitions |

The crossing and mirror also have their own inputs outside these 255. For example the four-site contradiction uses a compression theorem. The $12\times12$ Gram identity computes an equality test. The compression theorem establishes a lower bound on the cost of approximating many such tests. These are different mathematical statements. A change of basis alone supplies no new lower bound.

## Verification and attribution

[OpenAI math][upstream] is pinned at `0a7d702ba75db81ba09de7600adeefcd637588c1` under [Apache 2.0](../../../../UPSTREAM-LICENSE). The original argument in Part I and the reused ingredients in Part II retain that attribution. The [build recipe](verify_phase.py) constructs the version-specific sources. Older source files linked here can include additional theorems. Use the [trace](evidence/report.json) to determine which declarations actually enter `FieldTarget.AxisPhase.supplied_erh`.

The [empty-environment replay](evidence/replay.log) reports `BODY_EQUAL` for `ExtendedRiemannHypothesis.Statement`, a closure of 163,444 declarations and only `propext`, `Classical.choice` and `Quot.sound`. The phase build imports 798 upstream modules, with 760 contributing reachable declarations. The proof uses the Super Zeta observations for calibration and the normalized order difference for the analytic step. The relative quotient above explains that difference in the doubled coordinate. The phase trace itself does not certify a new field root spectrum or an independent proof of the compression theorem.

The [quotient build](rooted/verify_rooted.py) first forms the cylinder matrix obstruction directly from the patch, two cuts and host. It then proves the all-field quarter-line statement and returns to the standard variable. Its [trace](rooted/evidence/report.json) reaches 163,545 declarations in 5,447 modules, including the relative-order calculation, the cylinder matrix product and the same 760 OpenAI modules. Its [separate empty-environment replay](rooted/evidence/replay.log) passes at trust zero with the same three axioms. The proof uses the continued root function. The original convergent-series formula is proved separately in [RootedOrders](rooted/RootedOrders.lean).

The [series proof](series/README.md) puts the convergence argument inside the all-field proof. Its [trace](series/evidence/report.json) follows the proof from `Series.supplied_erh` to `SuperZeta.UnitSpectrum.root_hasSum` through uniqueness and calibration. It also follows the matrix product to the twelve-class row identity. The [replay](series/evidence/replay.log) checks a closure of 164,516 declarations across 5,477 modules with the same three axioms and returns `BODY_EQUAL`. The 760 contributing OpenAI modules are unchanged. This version changes how we obtain and use the field function.

The [finite-prefix proof](prefix/README.md) uses the two tail estimates and the comparison of exponential and polynomial decay. Its [trace](prefix/evidence/report.json) includes 172 watched paths. The [replay](prefix/evidence/replay.log) checks 164,592 declarations in 5,480 modules, with the same axioms and upstream proof modules. Each observation is finite in the two sums. The number of indices in the test is unbounded.

The [joint matrix proof](recovery/README.md) replaces the chosen entire function in the field quotient by a reconstructed Taylor series. Its [driver](recovery/RecoveryPaths.lean) also checks the shared uses of the inverse and class pairing along seven proof routes. The [trace](recovery/evidence/report.json) follows 198 theorems, and the [replay](recovery/evidence/replay.log) checks 164,658 declarations in 5,486 modules with the same three axioms. The set of contributing OpenAI modules remains unchanged.

The [single-limit proof](grid/README.md) applies the inverse bound at the actual nodes of the root samples. Its [driver](grid/FiniteGridPaths.lean) checks eight proof routes, including the one from the all-field conclusion to that bound. The [trace](grid/evidence/report.json) has 216 watched paths. The [replay](grid/evidence/replay.log) checks 164,731 declarations in 5,491 modules with the same three axioms. Of 798 OpenAI modules imported, 761 contribute. The additional module is [MatrixApprox.Defs][matdefs], used for the coordinate change and the entrywise norm bound.

For reproduction see [the phase commands](README.md#what-the-proof-uses) and [the quotient commands](rooted/README.md#evidence). The saved-report check, a build from source and replaying the proof terms are separate operations.

[main]: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Main.lean
[primes]: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Primes/Theorem.lean
[dirichlet]: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Primes/Dirichlet.lean
[frob]: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Primes/FrobZeta.lean
[zeta]: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Primes/Zeta.lean
[target]: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Primes/Target.lean
[selection]: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Primes/Select/Proof.lean
[rounding]: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Primes/Round/Statement.lean
[scale]: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Primes/Scale.lean
[gain]: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Comparison/Gain.lean
[tag]: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Comparison/TagTest.lean
[crossing]: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Tensor/Diagonal/PatchCrossing.lean
[host]: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Tensor/Diagonal/Host.lean
[diag]: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Tensor/Diagonal/Final.lean
[cube]: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Schanuel/Cube/Amplification.lean
[height]: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Price/Height/Spec.lean
[descent]: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Price/Descent.lean
[transfer]: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Activation/Transfer/Main.lean
[places]: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Activation/High/Places.lean
[decoder]: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Activation/Extraction/Interpolate.lean
[upper]: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Activation/Theorem.lean
[read]: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Read/CostBounds.lean
[witt]: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Marginal/WittInterpolation.lean
[fan]: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Reflection/Fan/Compose.lean
[mirror]: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Reflection/Mirror/Spec.lean
[digit]: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Comparison/DigitCircuit.lean
[foundation]: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Resonance/Integration/Foundation.lean
[fork]: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Resonance/Tangent/Power.lean
[saturation]: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Comparison/Saturation.lean
[secant]: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Resonance/Secant/Proof.lean
[newton]: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Clock/Window/Newton.lean
[template]: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Clock/Window/Template.lean
[merge]: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Clock/Upgrade/Merge.lean
[progress]: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/DigitSum/Invariant.lean
[step]: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/DigitSum/Successor.lean
[lower]: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Comparison/UnboundedGain.lean
[finish]: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Comparison/CriticalLine.lean
[upstream]: https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1
[roots]: ../../../../../../../lean-ideal73/SuperZeta/UnitSpectrum.lean
[multiplicity]: ../../../../../../../lean-ideal73/SuperZeta/Multiplicity.lean
[vandermonde]: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Shared/Grid/Vandermonde.lean#L243-L246
[matdefs]: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/MatrixApprox/Defs.lean
