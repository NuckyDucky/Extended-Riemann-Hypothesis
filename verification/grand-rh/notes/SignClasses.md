# Ordered products and scalar classes of sign words

[Local arithmetic](Ordered.md) · [Integer calculation](../checks/SignAtlas.py) · [Finite results](../checks/SignAtlas.json)

The ordered product remembers the whole string as a function of the input. Its paired real reading remembers the length and the smaller of the two sign counts, even though it forgets some order. **Any choice of one word per minority count at a fixed positive length gives a rational basis** for all trace polynomials of that parity up to that length.

I give written proofs of the product and basis results. Both hold at every length. The classification of accidental scalar equalities at normalized Δ prime powers covers lengths **1 through 20**, with every positive exponent. It compares the two words at the **same** prime and exponent. I use the usual Δ input of integral $\tau(p)$, the bound $|\tau(p)|\le2p^{11/2}$, and the indicated small coefficients. These are hypotheses for the transfer. No proof of nonvanishing of every $\tau(p)$ is needed.

## 1. From a word to a Laurent polynomial

Write signs as $+1,-1$. Fix $c=e^{-i\pi/3}$, $z$ on the unit circle and $t=z+z^{-1}$. Under the complex matrix representation of $a+bj$ with first row $(a,b)$ and second row $(-\bar b,\bar a)$, set

$$
 D=\begin{pmatrix}c&c\\-\bar c&\bar c\end{pmatrix},
 \qquad Q_s=D\,\mathrm{diag}(z^s,z^{-s}),\qquad A=Q_+,\quad F=Q_- .
$$

These are the two exponent-one slots in [Signs.lean](../Signs.lean) at a repeated normalized address. In a prime-power application the exponent has already been absorbed in $z$. For a word $w=s_1\cdots s_n$, use

$$
 W_w=Q_{s_1}\cdots Q_{s_n},\qquad L_w=\mathop{\mathrm{tr}}\nolimits(W_w),
 \qquad E_w=-L_w-L_{-w}.
$$

Here $-w$ flips every sign. The matrix trace equals twice the quaternion real part, so the paired trace is $-2(\Re W_w+\Re W_{-w})$. I keep the factors at determinant 2. Cyclic rotation preserves the trace. For reversal, reflect the imaginary coordinates in a plane containing the two generators' imaginary vectors. This fixes both generators and reverses multiplication because the reflection negates the transported cross product. Its real coordinate is unchanged. The paired trace is therefore constant under rotation, reversal and simultaneous sign flip.

Let $u$ run over sign strings of length $n$, with $u_{n+1}=u_1$. Define $K(u)=\sum u_i$ and $k(u)$ to be half the number of cyclic switches, equivalently the number of transitions from − to +. In the trace expansion choose column $u_i$ in factor $i$. Its row is $u_{i-1}$. The diagonal contributes $z^{s_i u_i}$, and the entries of D contribute a sign at each − to + transition and a phase $c^{K(u)}$. Therefore

$$
 L_w=\sum_u(-1)^{k(u)}c^{K(u)}z^{n-2d_H(w,u)} .
$$

Replacing $u$ by $-u$ in the flipped word conjugates the phase while keeping this exponent. Thus

$$
 h_r=[z^{n-2r}]E_w=
 \sum_{d_H(w,u)=r}(-1)^{k(u)}[-2\cos(\pi K(u)/3)] .
$$

The six possible bracket values are $-2,-1,1,2,1,-1$ in order modulo 6. In particular $h_0\ne0$. Complementing $u$ gives $h_{n-r}=h_r$. The reciprocal Laurent polynomial is an integer polynomial of degree exactly n in t, of parity n. Indeed $z^a+z^{-a}$ satisfies the recurrence with initial values $2,t$ and next value t times the current one minus the preceding one. For positive a it is monic of degree a.

For $\chi_j=\sum_{\ell=0}^j z^{j-2\ell}$, the character of symmetric power j with representation degree $j+1$, comparison from the top exponent down gives

$$
 E_w=\sum_{r=0}^{\lfloor n/2\rfloor}(h_r-h_{r-1})\chi_{n-2r},\qquad h_{-1}=0.
$$

The **labelled** trace also needs
$g_r=\sum_{d_H=r}(-1)^{k(u)}2\sin(\pi K(u)/3)/\sqrt3$.
Its Laurent coefficient is $(-h_r-i\sqrt3\,g_r)/2$. The other label negates the entire g vector, and $g_{n-r}=-g_r$. Hence the unordered pair keeps g up to one common sign. Summing destroys g. Keeping the signed count separately at each $(K,r)$ tests equality for every unit clock by uniqueness of Laurent coefficients in the two variables. For the paired trace combine counts at K and $-K$.

To compute these sums, let $B_r$ sum a function over strings at Hamming distance r and let $J=B_1$. Counting a single bit flip followed by a distance-r move gives

$$
 JB_r=(r+1)B_{r+1}+(n-r+1)B_{r-1},\qquad B_{-1}=0 .
$$

For an endpoint at distance $r+1$ the first flip must remove a differing coordinate. At distance $r-1$ it must add one. This proves the exact divisions in [SignAtlas.py](../checks/SignAtlas.py).

For example, the mixed class of --+ has $h=(1,4,4,1)$ and $E=3\chi_1+\chi_3$. The alternating class of +-+- has $h=(-2,-4,10,-4,-2)$ and $E=14-2\chi_2-2\chi_4$. The first uses representation degrees 2 and 4. The second uses degrees 3 and 5 after removal of the trivial character.

## 2. The full operator reads the last letter

Write $e_s$ for a coordinate column. The highest Laurent coefficient is

$$
 [z^n]W_w=\left(\prod_{i=1}^{n-1}D_{s_i,s_{i+1}}\right)D e_{s_1}e_{s_n}^{\,T}.
$$

Each factor must contribute exponent +1, so only the indicated choices survive. Every entry in the sole occupied column is a unit of $\mathbb Z[c]$. Equal products have equal length by determinant $2^n$, then equal last letter by this column. Right cancellation and induction recover every letter. This is a labelled assertion. A simultaneous change of labels exchanges the names of the two generators.

At a fixed input where z is not an algebraic integer the same conclusion holds. Otherwise cancel a common suffix until two distinct final letters remain. In the column occupied by just the first leading term, an entry of the difference has unit leading coefficient. Multiplying by the appropriate power of z clears negative exponents. Division by that unit gives a monic polynomial over $\mathbb Z[c]$ vanishing at z. Since c is integral, transitivity of integrality contradicts the input condition.

For Δ take $\alpha\beta=1$, $\alpha+\beta=\tau(p)/p^{11/2}$, $z=\alpha^m$, $m\ge1$, and $\beta=\bar\alpha$. Suppose $\tau(p)\ne0$. Put $x=\tau(p)^2/p^{11}$. If x were integral then $p^6\mid\tau(p)$, so $p\mid x$. This contradicts $0<x\le4$ when $p\ge5$. For $p=2,3$, $\tau(2)=-24,\ \tau(3)=252$ also give nonintegral x. If z were integral, $\alpha$ would be integral by $X^m-z$, hence so would its conjugate and the rational number $x=(\alpha+\beta)^2$. This is impossible. Thus labelled products are distinct at every such prime power.

If $\tau(p)=0$, then $\alpha=\pm i$. At even m the factors coincide. At odd m $F=-A$, so at fixed length only the parity of the number of minus signs remains in the product. The scalar claims for nonzero $\tau(p)$ below exclude this case.

## 3. Why every choice of representatives gives a basis

Fix $n\ge1$ and $j=\min(\# +,\# -)$. Work modulo 2 in the Laurent ring over $\mathbb Z[c]/2$. The matrix D becomes the outer product $(c,\bar c)^T(1,1)$. Both generators therefore have the same column factor. Multiplying rank-one matrices and taking the trace shows that $L_w$ reduces to the product of the individual traces, independent of order. With $a=\mathop{\mathrm{tr}}\nolimits A,\ b=\mathop{\mathrm{tr}}\nolimits F$ one has $a+b=t,\ ab=t^2-3$ by expansion. Consequently

$$
 E_w\bmod2=(1+t^2)^j\,S_{n-2j}(t),\qquad S_\ell=a^\ell+b^\ell.
$$

These are polynomial identities because the symmetric sums satisfy the two-root recurrence and substitution $t=z+z^{-1}$ is injective by highest Laurent exponent. At $t=1$ the reduced quadratic has roots 0 and 1, so $S_\ell(1)=1$ for $\ell>0$. For $n>2j$ the order of vanishing at $t=1$ is exactly $2j$. Distinct such orders give independent rows over $\mathbf F_2$ by looking at the least order in any proposed dependence.

For odd n this accounts for all $\lfloor n/2\rfloor+1$ rows. For even $n=2q$, the balanced row is even coefficientwise since $S_0=2$. Divide just that row by 2. At $t=0$ one has $F=-A$ and every balanced product is $(-1)^q A^{2q}$. Therefore $E_{\rm balanced}(0)/2=(-1)^{q+1}\mathop{\mathrm{tr}}\nolimits((A^2)^q)$. Here $\mathop{\mathrm{tr}}\nolimits(A^2)=-1$ and $\det(A^2)=4$. The trace recurrence starts at $2,-1$ and continues by negating the last term and subtracting four times its predecessor. It stays odd at every positive index. All other rows vanish at 0 modulo 2 since there $a=b$. Evaluation at 0 thus separates the divided balanced row, completing the independence proof.

The dimension of the space with monomials $t^n,t^{n-2},\ldots$ is exactly the row count. The determinant is odd at odd lengths and has exactly one factor of 2 at even lengths. This remains true in the character basis by its unit triangular change of coordinates. In particular equal polynomials have the same minority count, since two differing counts could have been included in a single independent choice. Equality also forces equal length by the leading coefficient.

I can complete any selection with distinct minority counts by using block words for the missing counts. For example the two length-three rows recover

$$
 \chi_3=(3E_{+++}-E_{++-})/5,\qquad
 \chi_1=(-E_{+++}+2E_{++-})/5 .
$$

The block ++- and the example --+ differ by a global flip.

## 4. Which polynomial equalities survive evaluation at Δ prime powers

**Finite specialization theorem.** Fix a prime p with $\tau(p)\ne0$ and any $m\ge1$. For two words of lengths 1 through 20, their paired scalar values at $t=\alpha^m+\beta^m$ are equal if and only if their integer polynomials E are identical.

Reduce $x=\tau(p)^2/p^{11}$ to denominator b. By Section 2 this is a positive power of p, so $b\ge p$. Define $C_0=2,\ C_1=X,\ C_{m+1}=X C_m-C_{m-1}$. Then

$$
 y=t^2=C_m(x-2)+2
$$

by applying the recurrence to $\alpha^2,\beta^2$. Since $C_m$ is monic integral of degree m for $m\ge1$, y has reduced denominator exactly $b^m$. Clearing the denominator leaves a numerator congruent modulo every prime dividing b to the mth power of the original reduced numerator. In particular $t\ne0$.

For distinct polynomials of **equal length**, write their difference as $t^e G(t^2)$, where $e=n\bmod2$. Its leading coefficient is the first nonzero difference of the h vectors. Earlier entries agree, and the character differences telescope with monic top terms. At each length, [SignAtlas.py](../checks/SignAtlas.py) groups h vectors by every common prefix and takes the range of the next entry within each group. This reaches every possible first difference, with no need to enumerate all pairs. The maxima in increasing length order are

$$
 0,1,1,4,5,8,9,24,16,32,36,96,64,128,128,384,288,544,576,1088 .
$$

Thus a zero of G would require $b^m$ to divide a nonzero integer of absolute value at most 1088 by the rational root theorem. An identically zero difference was excluded at the outset.

For **different lengths of the same parity**, the longer word contributes the only leading term, of absolute coefficient at most 2. For **opposite parity**, equality would imply equality of the squares. Their difference is a polynomial in y with a unique highest term of absolute coefficient at most 4. These two bounds also fall below the minimum possible b established next.

All primes above 1088 are excluded by $b\ge p$. For the primes up to 1088, [SignAtlas.py](../checks/SignAtlas.py) obtains the small coefficients by multiplying $q\prod_{k\ge1}(1-q^k)^{24}$ through degree 1088 using descending coefficient updates. Among these primes the minimum b is 32 and only $p=2$ has $b\le1088$. Consequently the only inputs requiring equal-length checks are

| p | m | y | Additional equalities |
|---:|---:|---:|---:|
| 2 | 1 | $9/32$ | 0 |
| 2 | 2 | $3025/1024$ | 0 |

[The saved exact check](../checks/SignAtlas.json) evaluates every distinct polynomial after removing the common parity factor within a length. The two tables have no extra collision. This proves the claim using the finite catalogue computations. It does not rule out additional aliases or specializations beyond length 20.

## 5. Reproducing the orbit counts

I ran `python -B SignAtlas.py` in [checks](../checks/SignAtlas.py) with NumPy 2.3.5. The program writes its JSON to standard output. The [recorded counts](../checks/SignAtlas.json) cover 2,097,150 nonempty words, grouped into 29,399 orbits under rotation, reversal and flip. These give 29,314 distinct paired polynomials. The first extra equality between orbits occurs at length 15.

The array indexed by all binary strings starts with the signed cosine formula at distance zero. The sphere recurrence computes each successive column through the middle. The script verifies all three symmetries on the entire array before selecting representatives. The absolute value in column r is at most twice the binomial coefficient ${n\choose r}$. Each intermediate recurrence numerator is bounded by $4n2^n<2^{31}$ through length 20. All subsequent polynomial evaluations use unbounded Python integers.

For $y=t^2$ and $e=n\bmod2$, the sequence $\chi_{2j+e}(t)/t^e$ starts at $1,y-1-e$ and continues by multiplying the last term by $y-2$ and subtracting its predecessor. This follows by two steps of the character recurrence. At $y=u/v$, the script stores term j multiplied by $v^j$ and accumulates each polynomial with common denominator $v^{\lfloor n/2\rfloor}$. The set of numerators has the same size as the set of rows at each length for both exceptional inputs. This calculation concerns the paired trace at one prime power. It does not fix a common orientation across different primes.
