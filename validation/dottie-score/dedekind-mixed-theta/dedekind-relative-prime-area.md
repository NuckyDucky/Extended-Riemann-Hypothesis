# Relative split-prime areas

## Main open question for the discriminant −23 sextic

For each $\varepsilon>0$, find $C_\varepsilon,\delta>0$ such that arbitrarily large $Y$ admit the bound

```math
\frac{\log(M_x/D_x)}{\lfloor x/2\rfloor}\le C_\varepsilon x^{1/2+\varepsilon}
\qquad (Y\le x\le Y^{1+\delta}).
```

The signed reading can fluctuate as the cutoff moves. This premise needs the upper bound at every point of the selected window. The modulus $M_x$ and the two gcds in $D_x$ are specified [below](#the-cubic-quotient-for-the-discriminant-23-sextic). [Exact Lean premise](Discriminant23CubicGcd.lean)

The same question can be posed on the analytic side. Let $H$ be the uncompleted class factor recovered from the theta reading and $E$ the explicit contribution from the prime at $23$ and the higher unramified powers. For $c>1$ and $s=c+2\pi i t$, put

```math
\mathcal W_c(x)=\Re\int_{-\infty}^{\infty}
x^s\frac{1-2^{s-1}}{s(1-s)}
\left(\frac{H'(s)}{H(s)}-E(s)\right)\,dt.
```

The marked Frobenius powers give the coefficients of $H'/H$. The existing forward transform sends the signed two-cutoff score to the indicated multiplier times the corrected logarithmic derivative. Fourier inversion reads the window back from the same analytic function, at every cutoff. Lean proves that $2\mathcal W_c(x)$ is the relative two-cutoff score and that the normalized gcd ratio differs from it by a quantity between $-30\log(2x)$ and $20\log(2x)$ for $x\ge2$. [Painted coefficients and correction](discriminant23-spectral-log.md) · [Contour inversion](TwoCutoffContourInversion.lean) · [Sextic score and rounding](Discriminant23ContourWindow.lean)

For the analytic estimate it also suffices to use the same contour with $H'/H$ as its last factor. The correction $E$ contributes at most $(\sqrt{2x}+1/2)\log(2x)$ in absolute value for $x\ge1$. Indeed, the cutoff weight is at most $1/2$, each unramified trace has magnitude at most $2$, and every higher power under the cutoff has $p\le\sqrt{2x}$. The powers of each such prime contribute at most $\log(2x)$ in total. The powers of $23$ contribute at most $\log(2x)/2$. This elementary estimate fits the $x^{1/2+\varepsilon}$ allowance. [Prime-power coefficients](Discriminant23RationalLogRegroup.lean) · [Formal higher-power bound for the relative score](DedekindFactorialCutoffArea.lean)

The sextic theorem takes the cofinal upper bound for $2\mathcal W_c(x)$ and the critical-line statement for the quadratic base $\mathbb Q(\sqrt{-23})$. The checked embedding into the cyclotomic field of modulus $23$ supplies the base from rational Dirichlet at that modulus. The inverse integral starts at $\Re s=c>1$. If a contour is moved across a zero of $H$, its logarithmic derivative contributes a pole. The two-cutoff multiplier is nonzero in $1/2<\Re s<1$. [Modulus-23 theorem](Discriminant23ContourWindow.lean) · [Pole and multiplier](TwoCutoffPoleData.lean) · [Certificate audit](dedekind-class-contour-replay-and-axioms.txt)

### What modulus 23 controls in the window

Use the same two-cutoff weight for each mass. Let $C_F(x)$ be the mass of primes splitting in the quadratic base, $A(x)$ the part that splits completely in the sextic, and $B(x)=C_F(x)-A(x)$ the remaining part. The relative score is

```math
2\mathcal W_c(x)=6\left(B(x)-\frac23 C_F(x)\right)
                =6\left(\frac13 C_F(x)-A(x)\right).
```

The quadratic character modulo $23$ detects the primes in $C_F$. Given the Dirichlet critical-line input at that modulus, the logarithmic prime prefix in these classes is $y/2+O_\varepsilon(y^{1/2+\varepsilon})$. If this prefix is $Q_F(y)$, the two-cutoff mass is $x\int_x^{2x}Q_F(y)y^{-2}\,dy$. This follows by integrating an individual prime's weight. It gives $C_F(x)=x\log 2/2+O_\varepsilon(x^{1/2+\varepsilon})$ uniformly in $x$. Inserting this into the score leaves the lower bound on $A(x)$ near $x\log 2/6$ over the whole late window.

The standard trace sums to zero in both sign fibers of $S_3$. The even fiber has traces $2,-1,-1$ and the odd fiber has traces $0,0,0$. In the compositum with the modulus-23 cyclotomic field, the common subfield is the quadratic base. Each rational residue therefore fixes the sign fiber. The sum of the traces in that fiber is zero under any weight depending only on the residue. The marked Frobenius readout retains the differences within the fiber. [Sign-fiber trace and exact window balance](Discriminant23ModulusWindowBalance.lean)

## Relative prime weights

For a tower $\mathbb Q\subseteq K\subseteq L$, let $r_K(p)$ be the number of prime ideals in $K$ of norm $p$. Subtracting the centered score for $K$ from the score for $L$ cancels the integer count. The weight at $p$ is then $(r_K(p)-r_L(p))\log p$.

When both fields are Galois over $\mathbb Q$, complete splitting upstairs implies complete splitting downstairs. Write $d_K=[K:\mathbb Q]$ and $d_L=[L:\mathbb Q]$. Outside the discriminants, the relative weight is

$$
\begin{cases}
0 & \text{if }p\text{ does not split completely in }K,\\
d_K\log p & \text{if }p\text{ splits completely in }K\text{ only},\\
-(d_L-d_K)\log p & \text{if }p\text{ splits completely in }L.
\end{cases}
$$

On each sufficiently late cutoff cell $m<x\le m+1$, the sum of these weights over $m/2<p\le m$ is exactly the difference of the two centered scores $D_L(m)-D_K(m)$. [Prime weights and cell identity](DedekindRelativePrimeArea.lean)

For the discriminant $-23$ example, the lower field $F$ is quadratic and the upper field $L$ has degree six. If $C_J$ is the log mass of completely split primes in $J$ in the same window, the relative score is $2(C_F-3C_L)$. The factor of two agrees with the square of the class factor in the Dedekind factorization. [Discriminant $-23$ prime score](discriminant23-spectral-log.md) · [Continued factorization](DedekindDiscriminant23CompletedProduct.lean#L246)

## The area estimate for the quotient

Write $P_{L/K}(x)$ for the relative cell score at $x$. For each $0<\kappa<1/2$, the remaining estimate asks for one $\delta>0$ and arbitrarily large $U$ with

$$
\int_U^{(1+\delta)U} e^{-u/2}\max\bigl(0,P_{L/K}(e^u)\bigr)\,du \le e^{\kappa U}.
$$

Suppose $\zeta_L=g\zeta_K$ away from $w=1$, with $g$ entire. On $\Re w>1$, subtracting the upper field's ideal von Mangoldt series from the lower field's gives $g'/g$. The part from higher prime powers extends holomorphically to $\Re w>1/2$. A zero of $g$ in $1/2<\Re w<1$ would produce a pole in the shifted Mellin transform of the prime score. The cofinal area estimate excludes that pole by the Landau window theorem. [Logarithmic derivative and nonvanishing](DedekindRelativePrimeArea.lean)

For a solvable Galois extension $L/K$, Lean constructs that entire factor. If $K$ satisfies Dedekind RH, the relative area estimate gives Dedekind RH for $L$. The window argument itself uses holomorphy on $\Re w>1/2$ and the product identity on $\Re w>1$. [Entire relative factor](DedekindSolvableQuotient.lean) · [Half-plane area criterion](DedekindRelativePrimeArea.lean)

## The relative score for any Galois group

For a Galois field $L/\mathbb Q$ with group $G$, I take $K=L^{[G,G]}$. Write $R_J$ for the entire continuation of $(w-1)\zeta_J(w)$. The proof embeds the abelian field $K$ in a cyclotomic field, where the pole-removed zeta is given by a Dirichlet product with the principal factor regularized. The rational Dirichlet critical-line input covers $1/2<\Re w<1$. Mathlib supplies Dirichlet nonvanishing on $\Re w\ge 1$ away from the principal pole and the nonzero regularized value at $w=1$. Together these give $R_K(w)\ne0$ throughout $\Re w>1/2$. [Abelian denominator in Lean](DedekindRelativeGaloisArea.lean#L64) · [Alpöge's rational Dirichlet statement](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/Main.lean#L10) · [Mathlib's nonvanishing theorem](https://github.com/leanprover-community/mathlib4/blob/0493595ecd5da8ef14742febab99728f98e948e8/Mathlib/NumberTheory/LSeries/Nonvanishing.lean#L397)

The quotient $R_L/R_K$ is therefore holomorphic on $\Re w>1/2$ and has the same zeros as $R_L$ there. On $\Re w>1$ it agrees with $\zeta_L/\zeta_K$. The half-plane area criterion excludes its strip zeros to the right of the critical line, and the functional equation supplies the left half. The resulting all-field theorem takes rational Dirichlet GRH and the relative split-prime area estimate for each nonabelian rational Galois field. The estimate uses $D_L-D_{L^{[G,G]}}$ in the same late cells and remains an explicit premise. [All-field Lean implication](DedekindRelativeGaloisArea.lean#L145) · [Galois descent](DedekindCyclicZetaDescent.lean)

## Relative nonsplit primes

In the same dyadic cell, write $C_K$ for the log mass of the primes that split completely in $K$ and $B_{L/K}$ for the log mass of those primes that fail to split completely in $L$. Outside the discriminants a prime that splits completely in $L$ splits completely in $K$. Thus $C_L=C_K-B_{L/K}$ and the upper-minus-lower cell score is exactly

$$
D_L-D_K=d_L B_{L/K}-(d_L-d_K)C_K.
$$

The positive area measures excess above the relative nonsplit fraction $1-d_K/d_L$, with the lower field's actual split-prime mass as the reference. Lean checks the equivalence of the two cofinal area statements and folds the nonsplit version into the all-field implication. [Exact cell identity and all-field criterion](DedekindRelativeNonsplitArea.lean)

In Alpöge's proof, the differentiation order and the length of the chain are separate parameters. The local gain uses $(a/p^h-w)_+$, and the size comparison gives a factor equal to the number of lifts on the prime remainder. A proof by this method for the relative area would need a corresponding divisibility gain for the primes counted by $B_{L/K}$ and a size estimate whose main term matches $(d_L-d_K)C_K$ in the cell score. The two arguments also use different weights, so a weighted lift estimate needs a matching area or Mellin implication. [Alpöge's description of the role of multiplicity](https://alpo.ge/remark.pdf) · [Rubinstein, §§5 and 12](https://math.uwaterloo.ca/~mrubinst/alpoge_claude_grh/rh-outline.pdf)

## The theta-lift cutoff

Let $H$ be the quotient of the pole-removed Dedekind zetas of the upper and lower fields $L$ and $K$. Set $F=-H'/H$ and $c=F(1)$. The raw coefficients of $F$ on $\Re s>1$ are the upper field's ideal von Mangoldt coefficients minus the lower field's. The centered sum is

$$
R(x)=\sum_{n\le x}\bigl(\Lambda_L(n)-\Lambda_K(n)\bigr)(x/n-1)_+-cx.
$$

Lean checks the coefficients at every prime power and the Mellin transform $(F(s)-cs)/(s(s-1))$. The continuation removes the singularity at $s=1$. At a real zero $\rho$ in $(1/2,1)$, of multiplicity $m$, the residue is $m/(\rho(1-\rho))>0$. This fixes the direction of the upper bound. [Coefficient formula](DedekindRelativeRampArea.lean) · [Mellin transform](RampLogMellin.lean) · [Pole and area proof](RampWindowPoleData.lean) · [Rubinstein, §5](https://math.uwaterloo.ca/~mrubinst/alpoge_claude_grh/rh-outline.pdf#page=13)

For every $0<\kappa<1/2$, the input is a width $\delta>0$ and arbitrarily large $U$ such that

$$
\int_U^{(1+\delta)U}\max(e^{-u/2}R(e^u),0)\,du\le e^{\kappa U}.
$$

Given rational Dirichlet GRH, Lean needs this bound only for each nonabelian rational Galois field over its maximal abelian subfield. The resulting theorem covers every number field. [All-field implication](DedekindRelativeRampArea.lean#L153)

## Two cutoffs and cumulative prime weights

With $R$ and $F=-H'/H$ as above, take both cutoffs at the same scale $x$ and write
$
Q(x)=R(x)-\tfrac12 R(2x).
$
This combination cancels the linear term exactly. Write $\Lambda_K(n)$ for the ideal von Mangoldt coefficient of $K$ at integer norm $n$. For $x\ge1$, Lean expresses $Q(x)$ as a sum with nonnegative weights of total $1/2$ applied to the cumulative differences
$
S(n)=\sum_{k\le n}\bigl(\Lambda_K(k)-\Lambda_L(k)\bigr),
\qquad
\lfloor x\rfloor\le n\le\lfloor 2x\rfloor .
$
An upper bound $B$ for these prefixes therefore gives $Q(x)\le B/2$. [Cutoff and prefix identity](TwoCutoffRamp.lean#L121) · [Prime-power coefficients](DedekindRelativeTwoCutoffArea.lean#L25)

For $\Re s>1$ the Mellin transform of $Q$ has the exact expression
$
\int_1^\infty Q(x)x^{-s-1}\,dx
=(1-2^{s-1})\frac{F(s)}{s(s-1)}.
$
The multiplier is nonzero for $\Re s<1$ and positive for real $s<1$. It preserves the poles from zeros in the target strip and the positive residue at a real zero. The continued transform is regular at $s=1$. [Mellin transform](TwoCutoffMellin.lean#L66) · [Pole data and exclusion](TwoCutoffPoleData.lean#L59)

The resulting sufficient arithmetic premise is that for each $\varepsilon>0$ there are $C,\eta>0$ and arbitrarily large $Y$ such that
$
S(n)\le Cn^{1/2+\varepsilon}
\quad\text{for every integer } n\in[\lfloor Y\rfloor,\lfloor Y^{1+\eta}\rfloor].
$
The two cutoffs turn this into the required positive-area bound. Together with rational Dirichlet GRH, this premise for every nonabelian rational Galois extension over its maximal abelian subfield gives Dedekind RH for every number field. [Exact window premise](TwoCutoffPrefixArea.lean#L16) · [All-field Lean implication](DedekindRelativeTwoCutoffArea.lean#L87)

### Prime products through the cutoff

Write $b>0$ for an auxiliary differentiation order, $a$ for the distinguished order, and $x=a/b$. The two-cutoff weight $W$ from Lean's `twoCutoffWeight` has the rescaling

```math
bW(x/n)=(a/n-b/2)_+-(a/n-b)_+.
```

These are the local ramps at partner orders $b/2$ and $b$ for the same order $a$. A determinant proof for this weight would need to control their difference in one comparison. [Cutoff identity](TwoCutoffRamp.lean#L16) · [Rubinstein, equation (12.14)](https://math.uwaterloo.ca/~mrubinst/alpoge_claude_grh/rh-outline.pdf#page=39)

I can state the same cumulative condition with ordinary rational primes unramified in both fields. For each $\varepsilon>0$, the higher prime powers change the prefix by at most $O(n^{1/2+\varepsilon})$. The finitely many ramified primes add a bounded correction. The window can keep its width and exponent. [Equivalent Lean premise](DedekindRelativePrimePrefix.lean#L172)

Let $C_K(n)$ be the sum of $\log p$ over the good primes $p\le n$ that split completely in the lower field $K$. Let $B(n)$ be the sum over the subset that fails to split completely in the upper field $L$. Write $d_J=[J:\mathbb Q]$. The cumulative score is
```math
S(n)=d_L B(n)-(d_L-d_K)C_K(n).
```
Suppose a positive integer $N$ is divisible by $p^r$ for every prime in the subset defining $B(n)$, with $r\ge1$. Its logarithmic size gives
```math
S(n)\le \frac{d_L}{r}\log N-(d_L-d_K)C_K(n).
```
To use this with the two-cutoff theorem, the right side needs an upper bound of order $n^{1/2+\varepsilon}$ at every integer cutoff in arbitrarily late windows of the prescribed width. The all-field theorem takes the rational Dirichlet critical-line result and this arithmetic input. [Exact score](DedekindRelativePrimePrefix.lean#L232) · [Divisibility bound](DedekindRelativePrimePrefix.lean#L252) · [All-field implication](DedekindRelativePrimePrefix.lean#L287)

### The factorial index for the discriminant −23 sextic

Pierrick Bousseau's explanation of the distinguished and idle derivative orders on RH Polymath prompted this factorial model. Here $b=\lfloor x/2\rfloor$ is the lower cap, $2b$ is the upper cap, and $a=\lfloor 2bx\rfloor$. For a squarefree integer $Q$ and $x\ge2$, put

```math
I_x(Q)=\frac{\gcd(a!,Q^{2b})}{\gcd(a!,Q^b)}.
```

For $p\mid Q$, its valuation in this index is $\lfloor 2bW(x/p)\rfloor$. At $p\le x$ both gcds reach their caps, so their difference is $b$. At $p>x$, the inequality $a\le x^2<p^2$ leaves only the first term in Legendre's formula. Dividing the log index by $2b$ therefore loses at most $5\log(2x)$ from the weighted prime mass. [Valuation and rounding](FactorialTwoCutoffIndex.lean) · [Alpöge's note on multiplicity](https://alpo.ge/remark.pdf) · [Rubinstein, equation (12.14)](https://math.uwaterloo.ca/~mrubinst/alpoge_claude_grh/rh-outline.pdf#page=39)

Let $P$ be the product of primes through $\lfloor 2x\rfloor$ that split completely in $\mathbb Q(\sqrt{-23})$, with $23$ omitted. Let $D$ be the nonnegative gcd of the coefficients of the remainder of $\prod_{0\le k<\lfloor2x\rfloor}(X-k)$ modulo $X^3-X-1$. At each prime in $P$, Lean proves that $p\mid D$ exactly when $p$ splits completely in the sextic. Thus $J_{\mathrm{non}}=I_x(P/\gcd(P,D))$ reads the nonsplit primes and $J_{\mathrm{all}}=I_x(P)$ reads every prime in the comparison. [Polynomial split test](Discriminant23FactorialSplitMask.lean) · [Application to the sextic](Discriminant23FactorialTwoCutoff.lean)

The signed score for degrees six and two is approximated by one explicit ratio

```math
R(x)=\frac{J_{\mathrm{non}}^3}{J_{\mathrm{all}}^2},
\qquad \frac{\log R(x)}{b}.
```

The weighted unramified score minus $\log R(x)/b$ lies between $-20\log(2x)$ and $30\log(2x)$. The Mellin comparison absorbs this rounding and the prime powers. With the rational Dirichlet critical-line input, the remaining premise for this sextic is an upper bound $\log R(x)/b\le Cx^{1/2+\varepsilon}$ throughout arbitrarily late windows $[Y,Y^{1+\delta}]$, with $C,\delta>0$ allowed to depend on $\varepsilon>0$. [Mellin area transfer](DedekindFactorialCutoffArea.lean) · [Sextic theorem and exact premise](Discriminant23FactorialTwoCutoff.lean)

### The cubic quotient for the discriminant −23 sextic

Put $m=\lfloor2x\rfloor$, $f=X^3-X-1$, and $G_m=\prod_{0\le k<m}(X-k)$.
For this construction take $P$ to be the product of **all** primes through $m$ except $23$.
Equivalently, take the radical of $m!$ and divide out $23$ if present. Use the same factorial index $I_x$ and put

```math
M_x=I_x(P),\qquad D_x=\#\bigl(\mathbb Z[X]/(f,G_m^b,M_x)\bigr).
```

Lean proves $R(x)=M_x/D_x$, including the cutoff floors. Write $r_p$ for the number of roots of $f$ modulo $p\ne23$. The $S_3$ classes give $r_p=3,1,0$ for complete splitting, a transposition, and a three-cycle, respectively. At a prime with exponent $e_p=\lfloor2bW(x/p)\rfloor>0$ in $M_x$, the local quotient has size $p^{e_p r_p}$. Each root lifts by Hensel's lemma and contributes a copy of $\mathbb Z/p^{e_p}\mathbb Z$. The remaining factor of the cubic is coprime to the falling factorial. The Chinese remainder theorem multiplies the local sizes, so the exponent in $M_x/D_x$ is $e_p(1-r_p)$. [Root count in Lean](Discriminant23CubicRootTrace.lean) · [Prime-power quotient](PolynomialCutoffPrimePowers.lean) · [Exact ratio](Discriminant23CubicCutoffQuotient.lean)

The same index is a product of two gcds. Let $V_m=\prod_{0\le k<m}|k^3-k-1|$ and let $C_m$ be the gcd of the coefficients of $G_m\bmod f$.

```math
D_x=\gcd(M_x,V_m^b)\,\gcd(M_x,C_m^b)^2.
```

The first gcd supplies the factor $p^{e_p}$ whenever the cubic has a root modulo $p$. The second supplies two more copies when the cubic splits completely. The cap $e_p\le b$ makes both tests exact through their full prime-power layer. [Two-gcd identity in Lean](Discriminant23CubicGcd.lean)

There is also an exact expression in terms of the three complex roots $\rho$ of $f$. The gamma recurrence gives $G_m(\rho)=(-1)^m\Gamma(m-\rho)/\Gamma(-\rho)$. Interpolating at the three roots gives the remainder itself.

```math
V_m=\left|\prod_{f(\rho)=0}\frac{\Gamma(m-\rho)}{\Gamma(-\rho)}\right|,
\qquad
G_m\bmod f=(-1)^m\sum_{f(\rho)=0}\frac{\Gamma(m-\rho)}{\Gamma(-\rho)}
\frac{X^2+\rho X+\rho^2-1}{3\rho^2-1}.
```

The product has size comparable to $((m-1)!)^3$. Indeed, after division by that factorial cube the remaining factors are $1-k^{-2}-k^{-3}$ for $2\le k<m$. Their product converges to a positive constant. The two-gcd bound concerns the part of the product and remainder content shared with $M_x$.

The integer $D_x$ is a lattice index with three rows. In the basis $1,\alpha,\alpha^2$ of $\mathbb Z[X]/(f)$, write $G_m(\alpha)^b=A+B\alpha+C\alpha^2$. The columns below generate the lattice. Its index is the gcd of its maximal minors by Smith normal form.

```math
\left[M_x I_3\ \middle|\
\begin{pmatrix}
A&C&B\\
B&A+C&B+C\\
C&B&A+C
\end{pmatrix}
\right].
```

The displayed matrix follows from $\alpha^3=\alpha+1$. The Lean replay verifies the polynomial-quotient identity. Given the rational Dirichlet critical-line input, its sextic theorem now takes the lower bound

```math
\log D_x\ge\log M_x-bC_\varepsilon x^{1/2+\varepsilon}.
```

For each $\varepsilon>0$, this must hold at every $x$ in arbitrarily late windows $[Y,Y^{1+\delta}]$ for some $C_\varepsilon,\delta>0$. The theorem takes this size bound as a hypothesis. [Sextic criterion in Lean](Discriminant23CubicGcd.lean)

Jaswal uses the same standard representation of $S_3$ for the totally real cubic of discriminant $148$. Its totally real Galois closure lets him choose a CM field containing the closure. [Jaswal, §§1 and 3](https://hexagonmath.org/pdf/2611.01307v1)

## Ordered readings on a Dottie disk

At a recovered input $w$, let $A(w)$ be the upper completed mixed-theta reading and $B(w)$ the lower one. I store both in $Q=A+Bj$. The difference $jQk-kQj$ recovers $A$ through $2i\overline A$. After right multiplication by $j$, the same difference recovers $-B$ through $-2i\overline B$. Lean checks the pair after the chart and its inverse, then identifies $A/B$ with $(\Gamma_L/\Gamma_K)(R_L/R_K)$ at that same input. [Quaternion recovery and quotient identity](DedekindRelativePaintedDottie.lean)

On a right Dottie disk the lower completed reading is nonzero once the rational Dirichlet premise is supplied for an abelian lower field. If a holomorphic weight times the recovered quotient has imaginary part bounded above by a strictly negative margin around the boundary, the disk theorem excludes an upper-field zero at every original point of the disk. The boundary inequality is an explicit input. [Painted disk theorem](DedekindRelativePaintedDottie.lean) · [Dottie signed-boundary theorem](DedekindWeightedDottieSamples.lean)

The original Super Zeta address is the continued root sum at $w/2$. I use its checked inverse on $15/32\le\Re w\le17/32$ and $\Im w\ge202$. The original-chart replay checks both Hamilton readings there and shows that the entire scaled right disk is in this domain whenever its reference height $T\ge203$ and its scale index $n\ge4$. [Original spectral address](../../../lean-ideal73/SuperZeta/QuarterLine/QuarticTurn.lean#L65) · [Disk containment and recovery](OriginalSpectralChartTwoSlot.lean)

## Reproducibility

Follow the [centered split-prime replay](dedekind-centered-prime-area.md#reproducibility) for the pinned Lean binary and `$imports`. Compile the centered and relative modules together with

~~~powershell
& ./replay-discriminant23-prime-areas.ps1 -CenteredSplitCells -RelativeSplitCells -LeanBin '<pinned-lean-bin>' -ImportPaths $imports -OutputFolder '<fresh-output>'
~~~

[Source hashes, build results and axiom reports](dedekind-relative-galois-replay-and-axioms.txt)

Add the compiled relative split-prime output to `$imports` to replay the relative nonsplit criterion.

~~~powershell
& ./replay-discriminant23-prime-areas.ps1 -RelativeNonsplitArea -LeanBin '<pinned-lean-bin>' -ImportPaths $imports -OutputFolder '<fresh-output>'
~~~

[Relative nonsplit replay and axiom reports](dedekind-relative-nonsplit-replay-and-axioms.txt)

For the centered ramp, add the compiled relative split-prime output and the compiled spectral-log replay to the import paths. Pass the pinned Deicyde source path from that replay.

~~~powershell
& ./replay-discriminant23-prime-areas.ps1 -RelativeRampArea -LeanBin '<pinned-lean-bin>' -ImportPaths $imports -LandauSource '<pinned-Deicyde-src>' -OutputFolder '<fresh-output>'
~~~

[Original centered ramp replay and axiom reports](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/blob/fad20f6d4d9e85409062d4e7f68617ccb0ee88c3/validation/dottie-score/dedekind-mixed-theta/dedekind-relative-ramp-replay-and-axioms.txt)

For the two-cutoff criterion, use the same imports and add the compiled output of `replay.ps1 -RightEdge`.

~~~powershell
& ./replay-discriminant23-prime-areas.ps1 -RelativeTwoCutoffArea -LeanBin '<pinned-lean-bin>' -ImportPaths $imports -LandauSource '<pinned-Deicyde-src>' -OutputFolder '<fresh-output>'
~~~

[Two-cutoff replay and axiom reports](dedekind-relative-two-cutoff-replay-and-axioms.txt) · [Prime-only prefix replay](dedekind-relative-prime-prefix-replay-and-axioms.txt)

For the factorial index, add both the compiled two-cutoff output and the compiled [discriminant-23 prime-log replay](discriminant23-after-axiom.md#replay) to `$imports`.

~~~powershell
& ./replay-discriminant23-prime-areas.ps1 -FactorialTwoCutoffIndex -LeanBin '<pinned-lean-bin>' -ImportPaths $imports -OutputFolder '<fresh-output>'
~~~

[Factorial index source hashes, build results and axiom reports](dedekind-factorial-two-cutoff-replay-and-axioms.txt)

For the cubic quotient, add the compiled factorial-index output to the same imports.

~~~powershell
& ./replay-discriminant23-prime-areas.ps1 -CubicCutoffQuotient -LeanBin '<pinned-lean-bin>' -ImportPaths $imports -OutputFolder '<fresh-output>'
~~~

[Cubic quotient source hashes, build results and axiom reports](dedekind-cubic-cutoff-quotient-replay-and-axioms.txt)

For the class contour, use the compiled [spectral-log replay](discriminant23-spectral-log.md#replay) and add the compiled cubic quotient and modulus-23 reduction to the same imports. These come from `-CubicCutoffQuotient` above and [`-DirichletMod23`](discriminant23-dottie-field-reading.md#replay), respectively.

~~~powershell
& ./replay-discriminant23-prime-areas.ps1 -ClassContourWindow -LeanBin '<pinned-lean-bin>' -ImportPaths $imports -OutputFolder '<fresh-output>'
~~~

[Contour replay, theorem premises and imported-certificate axiom reports](dedekind-class-contour-replay-and-axioms.txt)

For the painted disk theorem, add the output of the relative split-prime replay to `$imports`, along with the compiled outputs from `replay.ps1 -RelativeDottie` and `replay-discriminant23-spectral-log.ps1`. Then run

~~~powershell
& ./replay-discriminant23-prime-areas.ps1 -PaintedRelativeDottie -LeanBin '<pinned-lean-bin>' -ImportPaths $imports -OutputFolder '<fresh-output>'
~~~

[Painted disk replay and axiom reports](dedekind-relative-paint-replay-and-axioms.txt)

For the original spectrum chart, use Lean `4.33.1`. Build `SuperZeta.QuarterLine.QuarticTurn` and `ArchivedQuarticOrders` with Lake in [`lean-ideal73`](../../../lean-ideal73). Pass `.lake/build/lib/lean` from that project and the dependency library paths as `$chartImports`. In this directory run

~~~powershell
& ./replay-discriminant23-prime-areas.ps1 -OriginalSpectralChart -LeanBin '<lean-4.33.1-bin>' -ImportPaths $chartImports -OutputFolder '<fresh-output>'
~~~

[Original chart replay and axiom reports](dedekind-original-chart-replay-and-axioms.txt)
