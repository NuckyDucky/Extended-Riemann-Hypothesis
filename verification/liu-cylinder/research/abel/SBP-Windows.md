# The Gaussian reading and the degree-six example

I wrote out the two comparisons here. The Gaussian estimates and the interpretation of the degree-six shell in this note are paper calculations. The Lean proofs of the field and shell implications are [in the main note](SBP-Field.md).

## From reciprocal cutoffs to Gaussian windows

Put $\mu_K=\sum_{n\ge2}\Lambda_K(n)n^{-1}\delta_{\log n}$, $u=\log X$, and $A_K(u)=S_K(e^u)$, extended by zero for $u<0$. Each atom at $v$ contributes its mass times $(1-e^{v-u})\mathbf1_{u\ge v}$. This function is continuous at $v$ and its derivative jumps there by one. Consequently

$$
(D^2+D)A_K=\mu_K.
$$

For $g(u)=e^{-(u-t)^2/(2V)}/\sqrt{2\pi V}$, $t,V>0$, two integrations by parts give

$$
\int g\,d\mu_K=\int_0^\infty g(u)\,du+(1+c)g(0)-cg'(0)
+\int_0^\infty R_c(e^u)(g''(u)-g'(u))\,du .
$$

I apply the identity first to compactly supported smooth tests. The bound $\Lambda_K(n)\le d\Lambda(n)\le d\log n$ gives polynomial growth of the mass on unit log intervals, so Gaussian decay permits the limit. The $g(0)$ term includes the derivative of $u+c$ at zero. Dropping the lower endpoint would change the identity.

Suppose $|R_c(e^u)|\le C e^{-a u}$ for $u\ge0$ and $0<a<1$. An eventual bound extends to this range by enlarging $C$ on a compact interval. The integer version with $\theta=1-a$ gives the real version by [the bracket proof](FieldAbel.lean#L112-L175) with $D=0$, increasing the eventual constant from $B$ to $4(B+1)$. Completing the square shifts the center to $t-aV$ and multiplies the integral by $e^{-at+a^2V/2}$. Under that shifted Gaussian, with $z$ a standard normal variable,

$$
(g''-g')/g=(z^2-1)/V+(1-2a)z/\sqrt V+a^2-a.
$$

Since $\mathbb E|z^2-1|\le\sqrt2$ and $\mathbb E|z|\le1$, the exact identity implies

$$
\left|\int g\,d\mu_K-1\right|\le E_K(t,V)
=\left(\frac Vt+|1+c|+\frac{|c|t}V\right)g(0)
+C e^{-at+a^2V/2}\left(\frac{\sqrt2}V+\frac{|1-2a|}{\sqrt V}+a(1-a)\right).
$$

Here $\int_{-\infty}^0g\le(V/t)g(0)$ follows by integrating $(t-u)g(u)/V$.

### The direction of the split inequality

For the [actual Liu test](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/blob/fcb8fe0a5bb5a09d00a9979af4a7a9ed51f0bea0/verification/liu-cylinder/LiuPrime.lean#L20-L40) write $\lambda=\sqrt2/4$, $d=[K:\mathbb Q]$ and assume $K/\mathbb Q$ Galois. The measure

$$
\nu=\frac{\mu_{\mathbb Q}-(\lambda/d)\mu_K}{2(1-\lambda/d)}
$$

is nonnegative, including at higher powers. At an unramified prime, the [degree-one mass](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/blob/fcb8fe0a5bb5a09d00a9979af4a7a9ed51f0bea0/validation/dottie-score/dedekind-mixed-theta/DedekindGaloisSplitCells.lean#L98-L119) is $d\log p$ if $p$ splits completely and zero otherwise. Thus on a window avoiding the ramified primes the Liu summand is the corresponding $\nu$ atom times $g(\log p)(1-1/p)$. Omitting higher powers, discarding the Gaussian tails and inserting $1-1/p$ **only decrease** the answer. The upper test therefore costs at most

$$
\frac12+\frac{E_{\mathbb Q}(t,V)+(\lambda/d)E_K(t,V)}{2(1-\lambda/d)}.
$$

No unsigned truncation allowance is needed for this direction. For a two-sided comparison the omitted terms are exactly the integral of $g$ against $\nu$ outside the window, plus the in-window higher powers and $\sum_{p\ {\rm in\ window}}\nu(\{\log p\})g(\log p)/p$. For width $W$ a direct tail bound is

$$
\int_{|u-t|>W} g\,d\nu
\le \frac{\sqrt2\,e^{-W^2/(4V)}}{2(1-\lambda/d)}
\left(1+E_{\mathbb Q}(t,2V)\right).
$$

This uses $g_V(y)\le\sqrt2 e^{-W^2/(4V)}g_{2V}(y)$ on the omitted region. With $Y=e^{t-W}>1$, the last prime correction is at most $Y^{-1}\int g\,d\nu$. On the same window the higher-power correction is bounded by
$\sqrt2 C_\psi (1-2^{-1/2})^{-1}Y^{-1/2}/[2(1-\lambda/d)\sqrt{2\pi V}]$, using $\psi(x)-\vartheta(x)\le C_\psi\sqrt x$ on successive half-open dyadic intervals $[2^jY,2^{j+1}Y)$. At each interval I use the full cumulative bound at its upper endpoint and divide by its lower endpoint.

Take any fixed $0<\delta<1/12$, $a=1/2-\delta$, $V=\delta^2T/10^{12}$, $W=\delta T/20000$ and $t=T-i/T$ with $0\le i/T\le\delta T$. Then $t-W\to\infty$ uniformly, excluding the finitely many ramified primes. Also $W^2/(4V)=625T$, and

$$
-at+a^2 V/2\le[-(1/2-\delta)(1-\delta)+\delta^2/(8\cdot10^{12})]T
\le(-1/2+3\delta)T .
$$

The endpoint term is smaller still. Thus field Abel decay for $K$ and $\mathbb Q$ supplies the upper test for **all** sufficiently large $T$ at each such fixed $\delta$. The constants and the initial cutoff may depend on $K,\delta$, independently of $i$. The [repository quantifiers](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/blob/fcb8fe0a5bb5a09d00a9979af4a7a9ed51f0bea0/verification/liu-cylinder/LiuPrime.lean#L31-L41) require only arbitrarily small positive $\delta$ and arbitrarily large $T$.

### What I can recover in reverse

The full family of Gaussian measurements at all centers, down to variance zero, recovers $A_K(u)$ exactly. Integrate the smoothed density against $(1-e^{v-u})\mathbf1_{v\le u}$ over the real line and let $V\downarrow0$. For each atom, the convolution tends to the continuous kernel value at its location. The atoms through $u+1$ have finite total mass, and the remaining Gaussian tail for $V\le1$ is bounded by $e^{-(v-u)^2/2}$, summable against $\mu_K$.

The one-sided Liu data do not provide that family. A concrete test of the logical gap uses a positive model density $(1-b e^{-\alpha u})\mathbf1_{u\ge0}$ with $0<b<1$ and $0<\alpha<1/2$. Every normalized Gaussian reading is at most one, even before truncation. Its reciprocal cutoff, after subtracting $u$ and its unique limiting center $-1-b/\alpha$, gives exactly

$$
\frac b{\alpha(1-\alpha)}e^{-\alpha u}
+\left(1-\frac b{1-\alpha}\right)e^{-u}.
$$

It fails the square-root rate. This is a counterexample to inferring the rate from one-sided smoothing and positivity alone. The model is a continuous measure. It makes no counterexample claim about arithmetic primes or other arithmetic theorems using their structure.

## Removing the quadratic field at discriminant $-23$

For $X^3-X-1$, let $L$ be its [splitting field with group $S_3$](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/blob/fcb8fe0a5bb5a09d00a9979af4a7a9ed51f0bea0/validation/dottie-score/dedekind-mixed-theta/DedekindDiscriminant23Field.lean#L94-L119) and $F=\mathbb Q(\sqrt{-23})$ its [quadratic subfield](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/blob/fcb8fe0a5bb5a09d00a9979af4a7a9ed51f0bea0/validation/dottie-score/dedekind-mixed-theta/DedekindDiscriminant23Quadratic.lean#L86-L110). The polynomial discriminant is $-23$. The [absolute field discriminant of $L$](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/blob/fcb8fe0a5bb5a09d00a9979af4a7a9ed51f0bea0/validation/dottie-score/dedekind-mixed-theta/DedekindDiscriminant23Integers.lean#L197-L209) is $23^3$.

For $p\ne23$ put $g=\operatorname{Frob}_p$ and apply each column to $g^j$. The masses below are in units of $\log p$.

| Class of $g^j$ | trivial | sign | standard | $\Lambda_L$ | $\Lambda_F$ | $\Lambda_L-\Lambda_F$ |
|---|---:|---:|---:|---:|---:|---:|
| Identity | 1 | 1 | 2 | 6 | 2 | 4 |
| Transposition | 1 | −1 | 0 | 0 | 0 | 0 |
| Three-cycle | 1 | 1 | −1 | 0 | 2 | −2 |

The regular character is $1+\mathrm{sgn}+2\chi_{\rm std}$. Subtracting the quadratic reading $1+\mathrm{sgn}$ leaves $2\chi_{\rm std}$. My [indicator identity](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/blob/fcb8fe0a5bb5a09d00a9979af4a7a9ed51f0bea0/validation/dottie-score/dedekind-mixed-theta/S3QuadraticSign.lean#L59-L67) gives $\chi_{\rm std}=3\mathbf1_{g^j=1}-\mathbf1_{g^j\ {\rm fixes}\ F}$. [The arithmetic Frobenius formula](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/blob/fcb8fe0a5bb5a09d00a9979af4a7a9ed51f0bea0/validation/dottie-score/dedekind-mixed-theta/Discriminant23RationalFrobenius.lean#L180-L198) expresses the same conditions using inertia degree and ideal class order. At $23$ the unramified table cannot be applied. The prime-only shell excludes that prime altogether once $X\ge92$. The complete shell accounts for its higher powers through the general correction.

If $P_E$ denotes the centered prime-only shell of a field $E$, then for $X\ge92$

$$
P_L(X)-P_F(X)=2\sum_{X/4<p\le X} \chi_{\rm std}(g_p)\log p\,w_X(p).
$$

The two main terms cancel. A separate estimate of $P_F$ and an estimate of this signed sum, each $O_\varepsilon(X^{-1/2+\varepsilon})$, would suffice for $L$. The class sizes $1,3,2$ give $4\cdot1+0\cdot3-2\cdot2=0$. That calculation averages over the group. It leaves the actual weighted distribution in each prime interval to prove. A transposition contributes zero at the first power and four at the second, which is why I separated the higher powers before using the prime-only table.

## How far I can space the windows

The following argument works for $H_K$ and $P_K$. I also [verified the prime-only mesh in Lean](AbelSquareMesh.lean#L40-L182) using the maximum and minimum formula for the tent. Extend $w_X(n)$ by **zero** for $n>X$. As a function of $X$ at fixed $n$ it is continuous, zero up to $X=n$, then $1/n-1/X$ through $2n$, then $2/X-1/(2n)$ through $4n$ and zero afterwards. Its derivative has magnitude at most $2/X^2$ wherever defined. For $0<X\le Y$ it follows that

$$
|H_K(Y)-H_K(X)|
\le 2(1/X-1/Y)\sum_{n\le Y}\Lambda_K(n)
\le 2d(\log 4+4)(Y-X)/X .
$$

I used [Chebyshev's linear upper bound](https://github.com/leanprover-community/mathlib4/blob/b19a33db3379b26e9dd8e640ee93c4f0548fca0a/Mathlib/NumberTheory/Chebyshev.lean#L484-L500). The same estimate holds with only primes in the sum. For $0\le\theta<1$ it suffices to have, for every large $X$, **one** reading $Y\in[X,X+D X^\theta]$ with $|P_K(Y)|\le B Y^{\theta-1}$. The constant at $X$ is then at most $B+2d(\log4+4)D$. At $\theta=1/2$ one can even take the next integer square since $(\lfloor\sqrt X\rfloor+1)^2-X\le3\sqrt X$ for $X\ge1$. Mere unboundedness of a sequence of good samples does not impose that spacing.

## What an allocation of opposite signs would have to save

I can put a numerical target on a pairing argument for the sextic. In the interval $(X/4,X]$, give an identity prime mass $4\log p$ and a three-cycle prime mass $2\log p$ of the opposite sign. Allow fractional pairings up to the available masses. Write $U$ for the total unused mass on both sides and $T=\sum_{p,q} a_{pq}|p-q|$ for the distance weighted by the paired amounts $a_{pq}$.

As a function of $n$, the tent is bounded by $1/X$ and is Lipschitz with constant $8/X^2$. Its two interior derivatives are $1/(2n^2)$ and $-1/n^2$. Subtracting the paired weights and then bounding the unmatched portion gives

$$
|P_L(X)-P_F(X)|\le U/X+8T/X^2 .
$$

Thus on the square samples it would suffice to exhibit $U=O_\varepsilon(X^{1/2+\varepsilon})$ and $T=O_\varepsilon(X^{3/2+\varepsilon})$ along with the corresponding bound for $P_F$. The required unused mass is already at least the absolute difference of the two gross masses. This is a serious restriction on this particular method. [The finite overlap inequality](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/blob/fcb8fe0a5bb5a09d00a9979af4a7a9ed51f0bea0/validation/prime-cylinder/CylinderPrimePairOverlap.lean#L138-L172) controls a different pulse area and does not supply these estimates. A failure of this stronger pairing condition would leave the signed tent estimate open.
