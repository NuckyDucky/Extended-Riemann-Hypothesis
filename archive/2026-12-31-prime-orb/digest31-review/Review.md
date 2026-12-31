# Discriminant −23 · periodic cancellation and the squarefree ideal sum

31 December 2026 · Independent review of the [December 31 digest](../../../Downloads/HexagonMath_Digest_2026-12-31.md) and its [December 30 input](../../../Downloads/HexagonMath_Digest_2026-12-30.md).

**Evidence.** Sections 1–4 below are written mathematics with an [exact finite verifier](Verify31.py). The existing Lean declarations, receipts and graph checks are identified in section 5. No new Lean check, matrix submission, or publication was made for this review.

## 1. A sharp uniform bound for the signed ellipse coefficients

Let \(A(n),B(n)\) count all ordered, signed integer representations by

\[
Q_0(x,y)=x^2+xy+6y^2,\qquad Q_1(x,y)=2x^2+xy+3y^2,
\qquad a(n)=\frac{A(n)-B(n)}2.
\]

Give the weight \(h\) any complex values of modulus at most 1 on \(\mathbb Z/c\mathbb Z\), with \(c\) a positive integer. For every real \(X\ge1\) the following estimate holds.

\[
\boxed{\left|\sum_{1\le n\le X}a(n)h(n)\right|\le c\sqrt X.}\tag{1}
\]

The factor 1 is best possible in this formulation. Take \(c=X=1\) and \(h=1\). Equivalently, the sum over residues of the absolute signed coefficient totals is at most \(c\sqrt X\). For each fixed cutoff, the signs of those totals give a maximizing choice of \(h\).

The digest used 18 in place of 1. The proof here compares the two counts on one ellipse **before** rounding any row to an integer count. It uses the exact equality of complete residue histograms proved in [EllipseCRT30](../ellipse-crt30/EllipseCRT30.lean#L83). For the general lattice discrepancy method see [Coquand, Proposition 3.2](https://hexagonmath.org/pdf/2612.12286v1#page=5).

### 1.1 One common ellipse

Inside \(Q_0(r,s)\le4X\), scaled points \((2x,2y)\) represent the first count. The map \((x,y)\mapsto(x-3y,x+y)\) represents the second by the [determinant-four identity](../ellipse-geometry30/EllipseGeometry30.lean#L10). Its exact image has \(r\equiv s\pmod4\), since \(y=(s-r)/4,\ x=(r+3s)/4\). Both counts have weight \(h(Q_0(r,s)/4)\). The origin and all other common points cancel.

* For even \(s\), count \(r=s+2+4k\) positively.
* For odd \(s\), count \(r=s+4k\) negatively.

Write \(r_s=s+2\) for even \(s\), \(r_s=s\) for odd \(s\), and
\[
w_s(k)=(-1)^s h\big(Q_0(r_s+4k,s)/4\big),\quad
N=\lfloor4\sqrt{X/23}\rfloor,\quad L_s=\sqrt{X-23s^2/16}.
\]
Completing the square gives \((2r+s)^2+23s^2\le16X\). Thus the allowed integers \(k\) for \(|s|\le N\) lie in a closed real interval \(I_s\) of **length** \(L_s\). Twice the desired sum is \(\sum_{|s|\le N}\sum_{k\in I_s\cap\mathbb Z}w_s(k)\).

### 1.2 Signed row means have zero total

The row weight has period \(c\) in \(k\). Its mean \(\mu_s=c^{-1}\sum_{k\bmod c}w_s(k)\) has absolute value at most 1 and period \(2c\) in \(s\). The latter translation adds \(2c\) to both \(r,s\), changing \(Q_0(r,s)/4\) by \(c(3r+13s)/2+8c^2\), a multiple of \(c\) since \(r,s\) have equal parity.

To sum the means over one period, restore the canceled coset \(r=s+4k\) for even \(s\) on both sides. On the positive side with \(s=2j\), the two families give
\(Q_0(j+2k,j)\) and \(Q_0(j+1+2k,j)\). As \(j,k\) run modulo \(c\), these cover each ordered residue pair twice, even when \(c\) is even. On the negative side the values are \(Q_1(s+k,-k)\) with \(s\bmod 2c,\ k\bmod c\), also two copies of each pair. Equality of the two complete norm histograms now gives \(\sum_{s\bmod 2c}\mu_s=0\).

Every consecutive partial sum of these means has modulus at most \(c\). Drop whole periods and use the shorter of the remaining segment and its complement. Each positive level set of \(L_s\) is an interval of consecutive rows, and the greatest level is \(\sqrt X\). Summing by levels proves
\[
\left|\sum_{|s|\le N}\mu_s L_s\right|\le c\sqrt X.\tag{2}
\]

### 1.3 Rounding the rows when \(c\ge2\)

An interval of length \(L\) contains \(m\) integers, with \(\delta=L-m\in[-1,1]\). Write \(m=vc+t,\ 0\le t<c\). The residue counts are \(v\) or \(v+1\). Relative to \(L/c\), their total absolute deviation is at most
\[
\frac{2t(c-t)+|c-2t|}{c}.\tag{3}
\]
For \(t=0\) this uses \(|\delta|\le1\). Otherwise the exact expression has \(\delta(c-2t)\) in place of \(|c-2t|\). This includes a singleton endpoint. Writing \(j=|c-2t|\), the upper bound is \(c/2+(2j-j^2)/(2c)\). It is at most \(c/2\) for even \(c\), and \(c/2+1/(2c)\) for odd \(c\). For \(c\ge2\) both are bounded by \(5c/9\).

Combine (2) and (3), count \(2N+1\) rows, and divide by 2. For \(X\ge64\) the resulting bound divided by \(c\sqrt X\) is at most
\[
\frac12+\frac59\left(\frac4{\sqrt{23}}+\frac1{16}\right)<1.
\]
Indeed \(16/23<(9/10-1/16)^2\).

### 1.4 The unweighted case \(c=1\)

Here \(\mu_s=(-1)^s h(0)\) and each row has rounding error at most 1. Put \(L_{N+1}=0\) and \(d_j=L_j-L_{j+1}\). Symmetric summation gives
\[
\sum_{s=-N}^N(-1)^sL_s=\sum_{j=0}^N(-1)^j d_j.
\]
Concavity of \(\sqrt{X-23x^2/16}\) on its nonnegative domain implies that \(d_0,\ldots,d_{N-1}\) are increasing. Their alternating sum has the sign of its last term and magnitude at most \(d_{N-1}\). The final summand \((-1)^NL_N\) has the other sign. Both \(d_{N-1}\) and \(L_N\) are at most \(\sqrt{23(2N+1)}/4\), by the differences of the squares and the definition of \(N\).

Consequently the desired absolute sum is at most
\[
N+\frac12+\frac{\sqrt{23(2N+1)}}8\le\frac{\sqrt{23}}4N\le\sqrt X
\quad(N\ge24).
\]
The middle inequality at 24 reduces to \(196^2<41^2\cdot23\). After division by \(N\) its left side decreases. This covers \(X\ge828\).

### 1.5 Exact finite close

It suffices to check integer cutoffs, since the numerator is constant between integers and the right side increases. The bound \(Q_i(x,y)\ge(x^2+y^2)/2\) makes the enumeration finite. [Verify31.py](Verify31.py) performs the following integer comparisons using direct counts. [Result.json](Result.json) records the output. For each row the last column is the maximum of the **squared** numerator divided by \(c^2 X\), with the comparison value \(c=4\) in the last row.

| Cases | Integer cutoffs | Numerator | First maximum | Squared ratio |
|---|---|---|---:|---:|
| \(c=1\) | 1–827 | absolute prefix | 1 | 1 |
| \(c=2\) | 1–63 | sum over residue classes of absolute prefixes | 2 | \(1/2\) |
| \(c=3\) | 1–63 | same | 3 | \(1/3\) |
| all \(c\ge4\) | 1–63 | \(\sum_{n\le X}|a(n)|\) | 62 | \(169/248\) |

Together these finite cases and the two large-cutoff arguments establish (1). No character, zeta-function or zero-location input is needed for (1).

## 2. The finite Euler deletion and squarefree-ideal identities

For positive integers write \(m(n)=(A(n)+2B(n))/2\). Use the multiplicative Euler coefficient table for these forms, with \(\varepsilon(n)=(n/23)\) the quadratic character, and Dirichlet convolution denoted by \(*\). The table is a separate arithmetic input to sections 2–4. It can be used without identifying an analytic function. Interpreting the results as ideal sums uses the discriminant −23 class-character identification, as in [Outer, lines 7–16](../hex-window/Lead23/Outer.md#L7). The conjugate characters have equal sums at each norm.

Write \(b*a=1_*\), where \(1_*\) has its sole nonzero entry at 1. For each rational prime use a formal variable \(z\) for its powers. With \(t_p=a(p)\), the polynomials for \(b\) and the squarefree ideal coefficients \(q\) are

| Case | \(b_p(z)\) | \(q_p(z)\) | \(m_p(z)\) |
|---|---|---|---|
| Identity | \((1-z)^2\) | \((1+z)^2\) | \((1-z)^{-2}\) |
| Other split, or turn | \(1+z+z^2\) | \(1-z+z^2\) | \((1-z)^{-2}\) |
| Inert, or swap | \(1-z^2\) | \(1+z^2\) | \((1-z^2)^{-1}\) |
| Ramified 23 | \(1-z\) | \(1+z\) | \((1-z)^{-1}\) |

Here \(a_p=1/b_p\), \(m=\mathbf{1}*\varepsilon\) with \(\mathbf{1}(n)=1\) for every positive \(n\), and \(q_p(z)=b_p(z^2)/b_p(z)\). This is also the squarefree ideal Euler product because \(1+y=(1-y^2)/(1-y)\) at each prime ideal and conjugation exchanges the two nontrivial characters. It follows at the coefficient level that
\[
q(n)=\sum_{d^2\mid n}b(d)a(n/d^2),\qquad |q(n)|=|b(n)|.
\]
At an inert prime, the squarefree ideal of norm \(p^2\) contributes \(+1\) to \(q(p^2)\). Deleting squareful **rational** integers would discard it.

### A sharper deletion product

For a finite set of rational primes \(P\), let \(M_P(d)=b(d)\) when every prime divisor of \(d\) belongs to \(P\), and zero otherwise. This includes \(M_P(1)=1\). Multiplication of the local series gives exactly
\[
(M_P*a)(n)=a(n)\mathbf{1}_{\gcd(n,\prod_{p\in P}p)=1}.
\]
The weight \(k\mapsto h(dk)\) has period \(c/\gcd(c,d)\). Apply (1) at \(X/d\) for \(d\le X\), keep the smaller period, and extend the nonnegative majorant to the entire finite support. The result is
\[
\left|\sum_{\substack{n\le X\\ \gcd(n,\prod_{p\in P}p)=1}}a(n)h(n)\right|
\le c\sqrt X\prod_{p\in P}
\left(1+\frac{|t_p|}{\sqrt p\,\gcd(c,p)}
+\frac{|\varepsilon(p)|}{p\,\gcd(c,p^2)}\right).\tag{4}
\]
Factorization of the gcd across relatively prime prime powers justifies the product. At 23 the quadratic term is zero. In particular primes shared with the weight modulus cost less. The identity is algebraic. The numerical estimate uses the lattice cancellation in (1).

For \(P=\{p\le Y\}\) and \(Y=(\log X)^2\), Chebyshev’s bound and partial summation give logarithmic cost \(O(\sqrt Y/\log Y+\log\log(3Y))=o(\log X)\), so the product is \(X^{o(1)}\) even at this endpoint. The [earlier long-factor note](../ellipse30/Long.md#L89) uses this scale for a related parity flip. The surviving rational norms can still be composite. The weight cutoff here is distinct from the short ideal factor in Gao’s smoothed formula.

## 3. A finite route to a two-thirds logarithmic loss

The \(2/3\) exponent for the absolute inverse harmonic sum occurs already in [AggregateLift, lines 79–89](../orb-three29/AggregateLift.md#L79) via Euler logarithms. The following coefficient comparison gives a finite derivation with constants. It makes no claim of historical priority.

### 3.1 Cube comparison

Let \(u(n)=|b(n)|\). Then
\[
\boxed{u*u*u\ \le\ m*m*a\quad\text{coefficient by coefficient}.}\tag{5}
\]
In particular, the right side is nonnegative in spite of the signed factor \(a\). At each prime compare the following local series.

| Case | \(u_p^3\) | \(m_p^2a_p\) |
|---|---|---|
| Identity | \((1+z)^6\) | \((1-z)^{-6}\) |
| Turn | \((1+z+z^2)^3\) | \((1-z)^{-3}(1-z^3)^{-1}\) |
| Inert | \((1+z^2)^3\) | \((1-z^2)^{-3}\) |
| 23 | \((1+z)^3\) | \((1-z)^{-3}\) |

The inequality follows from comparing each finite geometric polynomial with the infinite geometric series and taking products with nonnegative coefficients. The turn factor uses \((1-z)(1+z+z^2)=1-z^3\). Multiplicativity proves (5).

### 3.2 Two harmonic estimates

Let \(S(t)=\sum_{n\le t}a(n)\) and \(H_a(T)=\sum_{n\le T}a(n)/n\). Equation (1) at \(c=1\) gives \(|S(t)|\le\sqrt t\). Through 23 the nonzero values are \(+1\) at \(1,6,8,23\) and \(-1\) at \(2,3,13,16\), checked by enumerating the forms. Thus \(S(23)=0,\ H_a(23)=5201/14352\), and every earlier \(H_a\le1\). For \(T\ge23\), partial summation gives
\[
H_a(T)\le \frac{5201}{14352}+\frac{1}{\sqrt T}+
\int_{23}^T t^{-3/2}\,dt\le \frac{5201}{14352}+\frac{2}{\sqrt{23}}<1.
\]
Only a one-sided bound is needed.

For the quadratic character the partial sums over the first period are
\[
1,2,3,4,3,4,3,4,5,4,3,4,5,4,3,4,3,4,3,2,1,0,0.
\]
The harmonic sum at 9 is \(C=5401/2520\), its maximum through 9. Every subsequent ordinary partial sum **starting at 10** is nonpositive because the cumulative sum at 9 is a global maximum. Partial summation with the decreasing weights \(1/j\) gives \(H_\varepsilon(T)\le C\) for all \(T\). Expanding \(m=\mathbf{1}*\varepsilon\) shows
\[
\sum_{d\le T}\frac{m(d)}d\le C H_{\lfloor T\rfloor},
\quad H_k=\sum_{j=1}^k\frac1j.
\]

### 3.3 The finite box and the new squarefree estimate

Set \(D=\lfloor\sqrt X\rfloor,\ Y=D^3,\ H_u(D)=\sum_{d\le D}u(d)/d\). Triples with each coordinate at most \(D\) have product at most \(Y\). By nonnegativity, (5), and the signed harmonic estimate,
\[
\begin{aligned}
H_u(D)^3
&\le \sum_{n\le Y}\frac{(m*m*a)(n)}n\\
&=\sum_{ij\le Y}\frac{m(i)m(j)}{ij}\,H_a(Y/(ij))\\
&\le\sum_{ij\le Y}\frac{m(i)m(j)}{ij}\\
&\le C^2\sum_{ij\le Y}\frac1{ij}
\le C^2\left(1+2\log Y+\tfrac12\log^2 Y\right).
\end{aligned}
\]
The penultimate inequality applies the mass estimate once to the inner sum, exchanges the resulting finite sums, and applies it again. The last one bounds \(H_{\lfloor Y/i\rfloor}\) by \(1+\log(Y/i)\) and uses a decreasing integral comparison.

Now \(h(d^2 k)\) has period \(c/\gcd(c,d^2)\). With \(\ell=\log D\), equation (1) on each inner sum gives
\[
\boxed{
\begin{aligned}
\left|\sum_{n\le X}q(n)h(n)\right|
&\le c\sqrt X\sum_{d\le D}\frac{u(d)}{d\gcd(c,d^2)}\\
&\le c\sqrt X\left[C^2(1+6\ell+\tfrac92\ell^2)\right]^{1/3}.
\end{aligned}}\tag{6}
\]

This yields \(O(c\sqrt X(1+\log X)^{2/3})\). At \(X=10^6\) the digest's multiplier of \(c\sqrt X\) is about 1,125.59. Equation (6) gives 10.57. These figures compare the two written upper bounds. Actual sums may be much smaller.

## 4. What this changes for the long factor

The relevant receiver in [Gao v2, Theorem B and equations (6)–(10)](https://hexagonmath.org/pdf/2612.05488v2#page=3) is a one-sided criterion about a smoothed sum at every sufficiently large scale. The argument shortens the inner factor **after** controlling whole rows. The cutoff in that paper concerns the norm of an ideal in a convolution. The cutoff in (4) concerns which rational primes have been deleted. The two operations have different effects.

At positive norm \(n>1\), write \(e(n)\) for the signed sum over squarefree ideals with a positive even number of prime ideal factors. Then \(2e(n)=q(n)+b(n)\). The unit is removed separately. For \(n=1\) the expression on the right equals 2 whereas \(e(1)=0\). The following cases explain why a good estimate of \(q\) leaves important information unresolved.

| Norm | \(q(n)\) | \(b(n)\) | \(e(n)\) |
|---|---:|---:|---:|
| \(31^2=961\) | 1 | 1 | 1 |
| \(37^2=1369\) | 1 | −1 | 0 |

The split pair over 31 consists of two distinct prime ideals. Over 37 the inert ideal is a single prime ideal. Both norms have zero rational primes occurring to exponent exactly one. Thus even the same \(q\) value and the same rational parity can give different ideal parity. Our [existing long-route reduction](../ellipse30/Long.md#L52) explicitly counts large **rational** primes occurring once. Its finite [parity transfer](../ellipse-long30/EllipseLong30.lean#L37) accepts a bound on the flipped sum and one on the zero block. It does not derive either bound or identify the two parity rules.

A useful exact comparison is available. For a threshold \(z\ge23\) let \(k_z(n)\) count rational primes above \(z\) occurring to exponent one, and \(g_z(n)=(-1)^{k_z(n)}b(n)\). In formal local series with variable \(T\), the ratio \(g_{z,p}(T)/q_p(T)\) is

* \(b_p(T)/q_p(T)\) at \(p\le z\),
* \(1\) at split primes \(p>z\),
* \((1-T^2)/(1+T^2)\) at inert primes \(p>z\).

This follows directly from the table in section 2. It identifies the small-prime factors and the remaining inert-square correction when comparing the two methods. The signed long sum still requires cancellation. In particular (6) estimates a periodic sum of \(q\); it does not itself estimate Gao's full \(Q_t\) with its varying inner kernel. Nor does it imply the required lower bound on \(\mathcal D(X)\), a prime-only square-root estimate, or the [actual coupled test (5)](../ellipse30/Long.md#L106).

The [Galois receiver source](../orb-reader30/verification/liu-cylinder/research/aggregate-receiver/FrobDischarge.lean#L18) has Git blob `62e43bcfeb4851942d0f13a288046bb290dcac23`, matching the digest. Its type takes `BaseRH K`, `AggregateNoExcess K`, `IsContinuation K f` and strip inequalities. The shorter header comment omits inputs that the caller must still supply.

### Other papers in the digest

* [Hao, Theorem 2.1 and Corollary 2.2](https://hexagonmath.org/pdf/2612.12765v1#page=2) compare a geometric detector with a Gaussian-prime set by symmetric difference. This can transfer a lower estimate for those counts. It gives no lower estimate for this fixed discriminant.
* [Duchet-Annez, Propositions 4.1 and 5.1](https://hexagonmath.org/pdf/2612.12535v1#page=14) identify a relative degree of freedom in a descent problem. This motivates checking whether supposedly independent labels really are independent. No identification with the present arithmetic setup is asserted.
* [Dong, Wang, Zhang and Zhao, Theorem 1.1](https://hexagonmath.org/api/v1/works/2612.12349v1/source?path=main.tex) give a low-moment estimate averaged over characters for nearly all prime moduli. It does not select the fixed cubic class character of this calculation.

The literature checks here concern the cited statements. They do not reproduce the digest's scan of 1,300 records or certify the full proofs of those papers.

## 5. Matrix and replay evidence

| Component | Evidence checked in this review |
|---|---|
| Geometry, CRT, grouped slices, interval counts and finite parity identities | [Nine attachments, 17 standard axiom reports and the original object identities](MatrixEvidence.json) were checked again using [the earlier verifier](../ellipse30/Verify.py). |
| Signed inverse, 23, two-step correction, swap and turn | The [Lean source](../ellipse-inverse30/EllipseInverse30.lean#L13), [successful log](../ellipse-inverse30/Inverse-3.log) and [current verification](InverseEvidence.json) agree on the 16 reports and linked object. The module had a matched build receipt with a deferred graph at review time. |
| Earlier inverse supplier | [The three existing audits](../ellipse-inverse30/InputAudits.json) include `FieldTarget.CylinderThesis.Ellipse.Product.inverse` in the historical `erh437` environment. Discovery's first bridge concerns `exists_rule` and the classification of a nonprincipal split prime. The [fresh full audit](ExistsAudit.json) confirms the two requested paths with 8,172 reached and no missing names. |
| Long transfer | [Fresh full audit](ParityAudit.json) reaches `parity_identity` and `parity_row` with 9,316 reached, zero missing and passing axiom policies. |
| New estimates | Written arguments, independently reviewed. The earlier Lean reports do not certify (1), (4), (5) or (6). |

The verification script can be run locally with `python -B -X utf8 Verify31.py`. It has no dependencies outside the standard library and emits JSON on standard output. [Result.json](Result.json) contains the script hash and results. Two runs agreed apart from elapsed time.

* The only finite cases needed in the proof of (1) are listed in section 1.5.
* As extra tests, the script compares enumeration in the original forms against the common rows through 100,000 and checks all 6,400,000 prefix/modulus pairs for \(1\le c\le64\).
* It computes the inverse by convolution, checks (5) coefficient by coefficient, compares the square-divisor sum against the local squarefree polynomial, and checks \(|q|=|b|\) on all 100,000 positive indices.
* Five deletion sets give 500,000 coefficient checks. The gcd factorization and shortening of periods pass 20,722 checks. The Euler interpretation as ideals uses the local arithmetic table and is not inferred from an independent enumeration of all ideals.

**Most useful formalization target.** The existing interval theorem compares the counts to the number of integer points divided by \(c\). Equation (3) needs the real length divided by \(c\). The endpoint rounding term in that passage matters. Next come the zero-period identity, the two row bounds and the small finite cases. The inverse proof is already available for reuse.
