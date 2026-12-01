# The Frobenius pairing of the three theta directions

Let $L$ be the splitting field of $f(X)=X^3-X-1$ over $\mathbb Q$, and let $F=\mathbb Q(\sqrt{-23})$. The three entries of the positive theta row, multiplied by $3$, are the derivatives $N_i=f'(\alpha_i)$ at the three roots of $f$. I use the order $(a,c,b)$ from the Fourier calculation. The $N_i$ have sum $3$, pairwise product sum $0$, and product $23$. Their polynomial is $g(T)=T^3-3T^2-23$. [Derivative labels and inverse](SexticThetaRoot.lean)

Baiying Liu pairs a direction at an embedding with a direction at its Frobenius partner in the proof of Proposition 8.4. Here is the calculation for the three-column block attached to $f$. Tim and Vladimir Dokchitser give the general Frobenius trace test and discuss this same sextic in their introduction. In their notation the diagonal calculation below takes $h(T)=T$ for $g$. [Liu, §8.5, Proposition 8.4](https://rh-polymath.zulipchat.com/user_uploads/99625/kmjO-xLDty5REw7N6-ZB4Bv3/Hexagon_2611.01371v3_GRH_Totally_Real_CM.pdf#page=32) · [Dokchitser and Dokchitser, pp. 1327–28, Theorem 1.1](https://msp.org/ant/2013/7-6/ant-v7-n6-p02-s.pdf#page=4)

The same paper identifies the weight-one form $q\prod_{n\ge1}(1-q^n)(1-q^{23n})$ for this sextic. Its coefficient at an unramified prime $p$ is the number of roots of $f$ modulo $p$, minus one. As an independent arithmetic check, expanding the product through $q^{2048}$ agrees with direct root counts at all 308 primes other than $23$ in that range. [Dokchitser and Dokchitser, p. 1327](https://msp.org/ant/2013/7-6/ant-v7-n6-p02-s.pdf#page=4) · [Exact coefficient replay](replay-sextic-trace-data.py)

## Which columns pair

Write $H_{ia}=N_{i+a}$, with indices modulo $3$. At a prime $p\ne 3,23$ splitting in $F$, Frobenius acts on the three labels by $i\mapsto i+t$. A completely split prime has $t=0$. A three-cycle has $t=1$ or $2$, according to the labeling at the chosen place. In the residue splitting field,

$$
B_e(a,b)=\sum_i H_{ia}^{p^e}H_{ib}
 =\begin{cases}9 & b=a+et\pmod3,\\0&\text{otherwise.}\end{cases}
$$

Indeed, a column paired with itself gives $\sum_i N_i^2=9$. Two different columns give the pairwise product sum $0$. The primes $101$ and $193$ are both $9$ modulo $23$. Modulo $101$ the cubic has roots $20,89,93$ and the $9$ stays on the diagonal. Modulo $193$ the cubic has no root, and the $9$ moves to another column and returns to the diagonal at depth three. The determinant is $9^3$ in either case. Quaternion painting keeps the labels ordered when the two Fourier phases are packed at the same Super Zeta input. Here the order tells which column to pair at the next step. [Pairing at every depth and its determinant](SexticFrobeniusGram.lean) · [Quaternion readout](WeightedThetaPaint.lean)

## A rational integer for each prime window

Put $T_n=\sum_i N_i^n$. Starting with $T_0=3,T_1=3,T_2=9$, the recurrence is $T_{n+3}=3T_{n+2}+23T_n$. The first diagonal pairing is $T_{p+1}$ modulo $p$. For every prime $p\ne3,23$ its residue is $9$ for three roots of $f$ modulo $p$, $0$ for no roots, and a third value for one root. If Frobenius fixes $a$ and swaps the two other derivative labels $b,c$, the residue is $a^2+2bc=3a(a-2)$. The two tests $0$ and $9$ can collide with this value only in characteristics $3$ or $23$. Using the $9$ test with the exception at $3$ gives the existing weighted complete-split mass at every cutoff. [Trace classifier and weighted mass identity](SexticTracePrime.lean)

### The direction of a Frobenius three-cycle

The diagonal reading gives $0$ at both $47$ and $71$. I recover the direction by comparing the same three derivative labels in two orders. Fix ordered roots $r_0,r_1,r_2$ of $X^3-X-1$ and set $\Delta=(r_0-r_1)(r_1-r_2)(r_2-r_0)$, so $\Delta^2=-23$. For an odd prime $p\ne3,23$ that splits in the quadratic base, I label the two ideals by the two residues of $\Delta$. Let $d$ be the smaller positive root of $d^2\equiv-23\bmod p$, and choose the ideal where $\Delta$ reduces to $d$. [Frobenius on the roots and the quadratic base](https://msp.org/ant/2013/7-6/ant-v7-n6-p02-s.pdf#page=4)

At a three-cycle write $N_i=3r_i^2-1$ and let $\sigma$ be arithmetic Frobenius at the chosen place. Reducing $N_i^p$ gives $N_{\sigma(i)}$. Thus the difference $T_{p+2}-T_{2p+1}$ reduces to $\sum_i(N_i^2N_{\sigma(i)}-N_iN_{\sigma(i)}^2)$. In the order $0\to1\to2\to0$ this is the negative of the product of the three ordered differences of the $N_i$. The reverse order changes its sign. The identity $N_i-N_j=-3r_k(r_i-r_j)$ and $r_0r_1r_2=1$ make that product $-27\Delta$. Lean proves this comparison for any field containing the labeled roots with the indicated power-map action. [Ordered trace identities](SexticOppositeTrace.lean#L55)

| $p$ | $d$ | $T_{p+2}\bmod p$ | $T_{2p+1}\bmod p$ | Difference mod $p$ | Turn |
| --- | --- | --- | --- | --- | --- |
| $47$ | $20$ | $24$ | $1$ | $23\equiv27d$ | $+2\pi/3$ |
| $71$ | $30$ | $22$ | $51$ | $42\equiv-27d$ | $-2\pi/3$ |

I take the positive direction to send $j$ toward $k$ about the $i$-axis. With $J=(1+\sqrt{3}\,i)/2$, conjugation by $J$ gives the forward turn and conjugation by $J^{-1}$ gives the reverse. The conjugate ideal exchanges them. Pairing the ideals adds the two conjugate phases to $-1$, so each prime contributes $+\log p$ to the signed window. [Kernel residue checks](SexticOppositeTrace.lean#L110) · [Class-character Euler factors](DedekindDiscriminant23EulerProduct.lean)

I represent the swap of the second and third roots by conjugation by $j$. Doing the swap first gives $Jj=(j+\sqrt{3}\,k)/2$. Doing the turn first gives $jJ=(j-\sqrt{3}\,k)/2$. Both products give half-turns on the imaginary quaternion space. Their axes lie at $\pi/3$ and $-\pi/3$ from $j$ in the $j,k$ plane. Lean checks the two products and their inequality. [Quaternion product theorem](SexticOppositeTrace.lean#L122) · [Rotation by quaternion conjugation](https://people.csail.mit.edu/bkph/articles/Stanford_AI_WP79-Salamin.pdf)

### The trace series and its common denominator

The same sequence gives all coefficients of one logarithmic series at the origin. Expanding the logarithms and using the recurrence gives

$$
F(z)=-\sum_i N_i\log(1-N_i z)=\sum_{n\ge1}\frac{T_{n+1}}{n}z^n,\qquad
F'(z)=\frac{9+69z+69z^2}{1-3z-23z^3}.
$$

Let $D_M$ be the least common multiple of $1,\ldots,M$. Clear the denominators of the first $M$ coefficients and take the common divisor

$$
G_M=\gcd\left(D_M,\ \frac{D_M}{n}T_{n+1}\ (1\le n\le M)\right).
$$

For $M/2<p\le M$, the only denominator divisible by $p$ is $n=p$, and $D_M$ contains exactly one copy of $p$. It follows that each good three-cycle prime in that interval divides $G_M$ exactly once. No other good prime in the interval divides it. For instance, in $(100,200]$ the eight such primes occur in the exact factorization

$$
G_{200}=78\,(127\cdot131\cdot139\cdot151\cdot163\cdot179\cdot193\cdot197).
$$

The factor $78=2\cdot3\cdot13$ comes from below the window. [Common denominator lemma](PrimeWindowDenominator.lean) · [Sextic specialization](SexticTracePrime.lean)

## Error from the smaller primes

If $\sqrt M<p\le M/2$ divides $G_M$, both $n=p$ and $n=2p$ test their numerators modulo $p$. On a three-cycle, the second numerator $T_{2p+1}$ takes one of the values $ab^2+bc^2+ca^2$ and $ac^2+ba^2+cb^2$, where $a,b,c$ are the derivative labels. Their product is $5382=2\cdot3^2\cdot13\cdot23$. Thus every prime divisor in this middle interval is at most $23$. For $M\ge529$ the middle interval contains none. Each remaining prime at most $\sqrt M$ contributes at most $\log M$ to $\log G_M$, since $G_M$ divides $D_M$. Writing $\mathcal C_M$ for the primes in $(M/2,M]$ at which $f$ is irreducible gives

$$
0\le \log G_M-\sum_{p\in\mathcal C_M}\log p
\le\lfloor\sqrt M\rfloor\log M\qquad(M\ge529).
$$

This bounds the error in reading the dyadic prime sum directly from $G_M$. The same denominator gives an exact extraction below. [Logarithmic error theorem](SexticTraceLogWindow.lean)

## From a single window to the sextic criterion

Let $H(M)$ sum $\log p$ over three-cycle primes through the integer $M$. Set $\widehat H(M)=H(M)$ below $529$. At larger cutoffs set $\widehat H(M)=\log G_M+\widehat H(\lfloor M/2\rfloor)$. A prime on the lower endpoint enters the next shell. Summing the errors gives, for $M\ge1$,

$$
0\le\widehat H(M)-H(M)\le K\sqrt M\log M,
\qquad K=(1-2^{-1/2})^{-1}.
$$

For real $x\ge1$, a prime $p\le x$ has weight $1/2$, a prime $x<p\le2x$ has weight $x/p-1/2$, and larger primes have weight zero. Use the same rule on positive integers to define $w_x(n)$, with $w_x(0)=1/2$. Put $N=\lfloor2x\rfloor$ and $d_x(n)=w_x(n)-w_x(n+1)$. These differences are nonnegative and sum to $1/2$. Write $C_F(x)$ for the weighted log mass of unramified primes splitting in $F$ and $A(x)$ for the portion splitting completely in $L$. Abel summation with $H$ gives $C_F(x)-A(x)$ exactly. With $\widehat H$ it gives

$$
\widehat B(x)=\sum_{n=0}^{N}d_x(n)\widehat H(n),\qquad
0\le \widehat B(x)-\bigl(C_F(x)-A(x)\bigr)\le \tfrac12 K\sqrt N\log N .
$$

Lean proves equivalence in both directions. For each $\varepsilon>0$, fix some $\delta>0$ and $C_\varepsilon>0$. The condition $\widehat B(x)\le 2C_F(x)/3+C_\varepsilon x^{1/2+\varepsilon}$ throughout arbitrarily late windows $[Y,Y^{1+\delta}]$ is equivalent to the earlier lower bound $A(x)\ge C_F(x)/3-C'_\varepsilon x^{1/2+\varepsilon}$ on such windows. The constants may change. The proof uses $\sqrt x\log x=O_\varepsilon(x^{1/2+\varepsilon})$ and keeps the full interval in both directions. [Original weights](TwoCutoffRamp.lean) · [Error, equivalence and sextic theorem](SexticTraceAverage.lean)

## Removing the lower primes

Write $m=\lfloor M/2\rfloor$ and $D_m=\mathrm{lcm}(1,\ldots,m)$, with $D_0=1$. The three-cycle prime product in $(M/2,M]$ is exactly

$$
H_M=\frac{G_M}{\gcd(G_M,D_m^2)}.
$$

For $p\le m$, halving the cutoff lowers the exponent of $p$ in the lcm by at most one. At least one copy remains in $D_m$, so its square contains the full power of $p$ occurring in $G_M$. For $p>m$ the divisor removes nothing. The trace test identifies the primes left in $H_M$, including the separate checks at $3$ and $23$. This works at every integer cutoff, down to the empty product. At $M=200$ the divisor removes exactly $78$. Repeated halving gives the exact prefix, and the original two-cutoff weights then give $C_F(x)-A(x)$ with zero extraction error. [Shell, prefix and weighted mass identities](SexticExactTraceWindow.lean)

## The two signs of the sharp window

For the interval $[x/2,x)$ put $x=e^u$ and $M=\lceil x\rceil-1$. The second trace test selects the primes where the cubic splits completely. In the same cleared gcd calculation use $T_{n+1}+9(n-1)$ in place of $T_{n+1}$, with numerator $1$ at $n=3,23$. At any other prime index $p$ this tests $T_{p+1}\equiv9\pmod p$. Dividing out the lower primes as above gives the completely split product $I_M$. Both $H_M$ and $I_M$ use integer arithmetic. [Two trace tests](SexticExactTraceWindow.lean)

Let $C$ be the sum of $\log p$ over unramified primes in this interval that split in the quadratic base. Then $C=\log H_M+\log I_M$. The two gcds give the class-factor reading

$$
g(u)=e^{-u/2}\bigl(3\log H_M-2C\bigr)
    =e^{-u/2}\log\!\left(H_M/I_M^2\right).
$$

A three-cycle contributes $+\log p$ and a completely split prime contributes $-2\log p$, before multiplication by $e^{-u/2}$. At $x=62$ the unshifted score is $\log(31\cdot41\cdot47/59^2)>0$. At $x=63$ it is $\log(41\cdot47/59^2)<0$. The integer cutoffs are $61$ and $62$ respectively. [Exact signed reading](SexticTraceArea.lean) · [Integer replay](replay-sextic-trace-data.py)

A class-factor zero with real part greater than $1/2+\kappa$ forces both signed areas above $e^{\kappa U}$ on every sufficiently late window of the chosen width. Thus for each $0<\kappa<1/2$ it suffices to find a fixed $\delta>0$ and arbitrarily large $U$ with

$$
\min\!\left(\int_U^{(1+\delta)U}\max(g(u),0)\,du,\;
             \int_U^{(1+\delta)U}\max(-g(u),0)\,du\right)\le e^{\kappa U}.
$$

The smaller sign may change between windows. The critical-line statement for characters modulo $23$ supplies the quadratic base. Under these two hypotheses the sextic satisfies Dedekind RH and the quaternion readings give a nonzero quotient at the original spectral input in the right half of the strip. On an individual Dottie disk the same modulus-$23$ input and a strictly negative weighted boundary reading suffice to exclude a class-factor zero there. [Two-sided pole theorem](Discriminant23PrimeArea.lean) · [Exact area and painted disk theorems](SexticTraceArea.lean) · [Ordered readings in the chart](Discriminant23OrderedSpectrum.lean)

## What the estimate would prove

The earlier factorial construction uses the cutoff modulus $M_x$ and a divisor $D_x$ formed from the gcds of the cubic values and the remainder coefficients. For $x=e^u\ge2$, the difference between $(\log M_x-\log D_x)/\lfloor x/2\rfloor$ and the signed contour score lies in $[-30\log(2x),20\log(2x)]$. Both errors fit inside the allowance $C_\varepsilon x^{1/2+\varepsilon}$. Lean therefore identifies the old factorial gcd bound and the new trace-average bound on the same cofinal windows. The old theorem asked for Dirichlet characters of every modulus. The comparison reduces that input to modulus $23$ for the same arithmetic bound. [Original gcd](Discriminant23CubicGcd.lean) · [Explicit rounding bounds](Discriminant23ContourWindow.lean) · [Equivalence and reduced hypothesis](SexticGcdComparison.lean)

The sextic theorem takes the window bound and the critical-line statement for the Dirichlet characters modulo $23$. Alpöge's compact Lean proof has the rational Dirichlet result at every modulus. Its theorem type matches the local premise. Replaying that upstream proof export against the pinned field library still encounters a changed Mathlib declaration. [Compact Dirichlet theorem](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/Main.lean) · [Pinned import audit](liu-v3-discriminant23-audit.md#the-existing-window-and-the-dirichlet-input)

For Dedekind RH over **every** number field, a separate Lean theorem takes one arithmetic hypothesis. Each finite Galois field over the rationals must satisfy the cofinal positive-area bound for its own completely split primes. The proof already passes from Galois fields to arbitrary number fields. With the Dirichlet theorem at all moduli as input, another route requires a relative bound only for nonabelian Galois fields. The splitting field of this cubic is one example. [Centered all-field theorem](DedekindCenteredPrimeArea.lean) · [Relative all-field theorem](DedekindRelativePrimePrefix.lean)

If the CM critical-line theorem is supplied, the Dottie reduction gives an equivalent target for all-field ERH. It asks for weighted disk coverage for non-CM Galois fields containing a primitive twelfth root of unity. The prime-area version of that CM reduction also takes ordinary RH as an input. [CM hypotheses and both conclusions](DedekindLiuCMTransfer.lean#L44-L62)

## Question about the determinant comparison

Can a choice of weighted theta derivatives retain this diagonal divisibility at the three-cycle primes in one global determinant? The local choice has a constraint visible by depth three, when the paired column returns to itself. Liu estimates derivatives of sections of the form (19), with the Frobenius partners and weights prescribed in (21). An application to this sextic would need such a family together with an Archimedean estimate for the same columns. [Liu, §8.5, equations (19)–(23)](https://rh-polymath.zulipchat.com/user_uploads/99625/kmjO-xLDty5REw7N6-ZB4Bv3/Hexagon_2611.01371v3_GRH_Totally_Real_CM.pdf#page=31)

## Reproducibility

Use PowerShell 7.4 or later and the pinned Lean 4.35.0-rc3 field environment. Set `$LeanBin` and `$ImportPaths` as in the theta-root replay, including the directories containing the compiled centered-area and relative-prefix theorems. Run the commands below from this directory. [Theta-root setup](discriminant23-theta-root.md#reproducibility) · [Centered-area setup](dedekind-centered-prime-area.md) · [Relative-prefix setup](dedekind-relative-prime-area.md)

The Lean command checks the prime classifier, both window extractions, the signed areas and the field criteria. Include the directory containing the compiled base prime-area replay in `$ImportPaths`. The arithmetic command uses the standard library in Python 3.9 or later. It compares the exact shell, halved prefix and signed rational product with independent cubic root counts through $2048$. The displayed logarithmic generating function follows by expanding at the origin. [Base area theorem](Discriminant23PrimeAreaClosure.lean) · [Runner](replay-discriminant23-prime-areas.ps1) · [Original weighted replay](discriminant23-trace-average-replay.txt) · [Exact area replay](discriminant23-exact-trace-area-replay.txt) · [Arithmetic replay](replay-sextic-trace-data.py)

~~~powershell
./replay-discriminant23-prime-areas.ps1 -ExactTraceArea -LeanBin $LeanBin -ImportPaths $ImportPaths -OutputFolder ./exact-trace-area-replay
python replay-sextic-trace-data.py
~~~

The direction check uses the same Lean version. To replay just the new module, omit `-ThetaFrobenius` and add the compiled theta Frobenius replay directory to `$ImportPaths`. [Direction replay and axiom output](discriminant23-opposite-trace-replay.txt)

~~~powershell
./replay-discriminant23-prime-areas.ps1 -ThetaFrobenius -SexticOppositeTrace -LeanBin $LeanBin -ImportPaths $ImportPaths -OutputFolder ./opposite-trace-replay
~~~
