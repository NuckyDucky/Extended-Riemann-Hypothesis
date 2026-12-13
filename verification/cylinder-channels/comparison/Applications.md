# Reading a number from a theorem

## Start at the pole

Write $Z(s)$ for the unit spectrum's continuation and $J(s)$ for its entire correction. I use the local coordinate $s-1/2$ to read the first number from $C=Z-J$.

$$
C(s)=2\pi^{-2s}(2^{2s}-1)\zeta(2s),\qquad
R=\lim_{s\to 1/2}(s-1/2)C(s)=\frac{1}{\pi}.
$$

The prefactor tends to $2/\pi$. The pole of $\zeta$ at $1$ contributes a factor $1/2$ when I use $s$ as the variable. The term $(s-1/2)J(s)$ tends to zero. The [complex limits for both functions](source/OddHalf.lean) follow from the project's reference calculation. Neither limit needs an independence theorem.

### Read the pole directly from the roots

Let $d$ be the positive solution of $\cos d=d$. Write $u_n=x_n+i t_n$ for the root at level $n+1$ and $r_n=\pi(n+1/2)$ for the corresponding reference position. The conjugate pair at $1/2$ contributes $p_n=2x_n/(x_n^2+t_n^2)$. The [unordered root sum](source/OddBoundary.lean) is summable exactly for $\Re s>1/2$. At the boundary, I can still measure

$$
\lim_{N\to\infty}\frac{1}{2\log 2}\sum_{n=N}^{2N-1}p_n=R.
$$

The band cancels the constant part of the diverging prefix. Its normalization follows from the [exact prefix identity](source/OddCutoff.lean). A second operation keeps the finite information. I subtract the reference contribution **at each level** and put the real root back once.

$$
J_N=d^{-1}+\sum_{n=0}^{N-1}\left(p_n-\frac2{r_n}\right),
\qquad
J_N-\frac{\pi+4}{\pi^2 N}\le J(1/2)\le J_N\qquad(N\ge1).
$$

The [level geometry](source/OddLevels.lean) gives a [summable difference](source/OddDifference.lean). With the same pairing of complex powers, [the resulting series equals the entire correction](source/OddRelative.lean) for $\Re s>0$, including $1/4+it$. At $1/2$ each omitted term has a definite sign. The [tail proof](source/OddHalfBracket.lean) bounds its total by a telescoping sum.

Run `python3 -B half_example.py 4096` in this directory. I get $0.289888984642\le J(1/2)\le0.290065643518$. With 65,536 levels the interval tightens to $[0.289981554710,0.289992595931]$. In the 4,096-level run, the last 2,048 pairs give a band reading of about $0.31825348$ against $R\approx0.31830989$. The [Python calculation](half_example.py) encloses the finite terms with outward rounding. It also checks the interval against separate numerical quadrature of the Mellin integral. Lean proves the tail inequality and the limits. The numerical calculations run separately.

### What changes when I use the integer grid?

The next [calculation with the same roots](Recovery.md) uses $2(H_{2N}-H_N)$ as the band weight. At $N=32768$ the error in the residue drops by a factor of about 1,500. I derive a product for $d$ from this grid, use the next block to recover the unit of measurement and recover $d$ again from integer moments. The last example removes the real squared root, scrambles the individual nonreal squares and recovers both $d$ and their common complex multiplier.

### The constant term recovers Euler's constant

With $P_N=d^{-1}+\sum_{n<N}p_n$, the same [cutoff proof](source/OddCutoff.lean) gives

$$
P_N-2R\log(\pi N)\longrightarrow A+J(1/2),\qquad
A=2R(\gamma+2\log 2-\log\pi).
$$

The factor $\pi$ inside the logarithm matters. It matches the finite part of the Laurent series in the coordinate $s-1/2$. The [two complex limits](source/OddFinitePart.lean) give $A$ for the corrected function and $A+J(1/2)$ for the full spectrum. From the two corrected coefficients alone I recover $\gamma=A/(2R)-2\log 2+\log(1/R)$. This calculation makes no transcendence claim about $\gamma$ or $A$.

### Continue through the half-integers

At the next half-integers I can just evaluate the continued function. A reader who measures the residue and the next three corrected values can recover four constants.

| Input | Reading | Recovered constant |
|---|---|---|
| $1/2$ | Residue $R$ | $\pi=1/R$ |
| $3/2$ | $C(3/2)=14R^3\zeta(3)$ | $\zeta(3)=C(3/2)/(14R^3)$ |
| $5/2$ | $C(5/2)=62R^5\zeta(5)$ | $\zeta(5)=C(5/2)/(62R^5)$ |
| $7/2$ | $C(7/2)=254R^7\zeta(7)$ | $\zeta(7)=C(7/2)/(254R^7)$ |

For odd $d\ge3$ the coefficient of $R^d\zeta(d)$ is $2(2^d-1)$. See the [sample calculation](source/OddSamples.lean) and [continued values](source/OddCorrected.lean). Keeping $R$ makes every change of coordinates reversible by rational functions on the given family.

### What survives the subtraction?

I apply [joint independence of $\pi$ and the odd zeta values](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/MixedTate/HoffmanBasis.lean#L13-L17) over the algebraic numbers. The [rescaling lemma](source/OddScale.lean) and [inversion of the first entry](source/OddHalf.lean) give joint independence of the full row of readings, including the residue. In [OddHoffman](source/OddHoffman.lean) the pinned theorem supplies the input directly. The assembled theorem `half_spectrum` has no remaining hypothesis. The original [root sum](source/OddConvergence.lean) and the [levelwise correction](source/OddRelative.lean) occur in its statement.

* At each $s=3/2,5/2,\ldots$, at least one of $Z(s),J(s)$ is transcendental. Two algebraic numbers have algebraic difference.
* More strongly, I can keep $R$ and pick **one member of every pair simultaneously** so that the whole family is algebraically independent. At a given step, keep the previous choices and the unprocessed differences fixed. If both current candidates were algebraic over the field generated by those fixed entries, so would be their difference. Pick an admissible candidate. Any polynomial relation would involve only finitely many choices and would already fail at a finite step. The [selection argument](source/OddChoices.lean) works over arbitrary fields.
* [One side contains an infinite independent subfamily](source/OddSelection.lean), since infinitely many choices must land on the same side. This does not identify which side wins at a specified sample.

## Recover the signed score from two integers

In a shell $m/2<p\le m$ take the primes congruent to one modulo twelve. Let $A$ be the product of the turn primes and $B$ the product of the completely split primes. Both empty products equal one. The two sets are disjoint, so $\gcd(A,B)=1$. Summing the weights $8\log p$ and $-16\log p$ gives

$$
S_m=8\log(A/B^2).
$$

At $m=853$ the ratio is $126259078261/500042736769$. The counts balance after weighting them by $1$ and $-2$, yet the logarithmic score is about $-11.01086$. Try changing the shell in the [offline lab](../../../docs/proofs/cylinder-lab.html). Save the HTML file and open it in a browser.

[PowerCylinder](source/PowerCylinder.lean) proves the ratio identity for every shell. For $\varepsilon>0$, [PowerRadical](source/PowerRadical.lean) takes the rational abc bound as input. It gives a constant $K>0$ uniform in $m$ and $k$. For $k\ge1$ and $A\ne B^2$,

$$
\mathrm{rad}(|A^k-B^{2k}|)\ \ge\
\frac{(\max(A,B^2)^k/K)^{1/(1+\varepsilon)}}{AB}.
$$

Here the radical counts each distinct prime factor once. Taking powers leaves the prime factors of $A$ and $B$ fixed. A growing lower bound forces new prime factors or larger primes in the difference. The output controls a radical. The upper bound on signed area uses a separate argument.

### A radical reading that retains the sign

I use the [rational reduction and finite obstruction](source/PowerInput.lean) from the pinned abc proof. The [growth rate](source/PowerRate.lean) of $\log\mathrm{rad}(|A^k-B^{2k}|)/k$ is $\log\max(A,B^2)$. The maximum loses the sign of the comparison. To retain it I perform two comparisons with $1$.

$$
S_{m,k}=\frac8k\log\frac{\mathrm{rad}(|A^k-1|)}{\mathrm{rad}(|1-B^{2k}|)}
\longrightarrow S_m.
$$

The Lean radical convention gives $\mathrm{rad}(0)=1$, so an empty side contributes zero to the logarithm. On a fixed finite window, the [signed limits](source/PowerSigned.lean) pass to the positive area. The exponent $k$ can depend on the window.

For each $0<\epsilon<1/2$, choose one $\delta>0$ and require that for every start threshold $t$ some $U\ge\max(t,0)$ works. On $[U,(1+\delta)U]$, the positive area of the radical score must be strictly below $e^{\epsilon U}$ for all sufficiently large $k$. This is the meaning of *arbitrarily late* here. [PowerTogether](source/PowerTogether.lean) proves the criterion equivalent to Dedekind RH for the degree-24 upper field. The [dependency trace](evidence/radical.json) detects the abc input and excludes the derived ERH theorem and its two tensor bounds from this equivalence.

For existence I apply the derived field theorem. In any prescribed open interval of widths inside $(0,1)$ I can choose one fixed width for the [distant pairs, prime score, twice-square blocks and eventual radical estimate](source/PowerTogether.lean). They hold at the same arbitrarily late starts. This common choice is extra information about the witnesses. These applications share a field proof.

## Return from field zeros to every separation

[HeckeArtinReturn](source/HeckeArtinReturn.lean) relates the project's Dedekind statement to the imported critical-line convention in both directions. Applying the imported implications gives ordinary RH and the stated Hecke and Artin critical-strip conclusions. The field input uses [the nonidentity selection assembly](source/DerivedComparisonERH.lean). The exact L-function hypotheses are those of the [upstream definitions](https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/LFunction).

In the ordered test, the four mass, four parity and four trace coordinates share one offset from the closed right cut. [TraceEvery](source/TraceEvery.lean) gives the following order of choices. Fix $0<\delta<1/1000$, $B>0$ and $\ell>0$. Beyond one time threshold, every time $T$, every choice of places $P$ and every natural separation $H$ satisfy

$$
B\cdot\mathrm{test}(P,\mathrm{cutoff}(T),H,T,\mathrm{radius}(T,\delta),\ell)
\le \frac{\ell^2}{2}e^{2\delta T}.
$$

The associated escape condition holds at the same $T$. For the distinct signed shell-pair criterion and the common windows see [FourRoutes](source/FourRoutes.lean). The [Lean reports](evidence/lean-reports.txt) and [source manifest](evidence/modules.json) record the local checks.
