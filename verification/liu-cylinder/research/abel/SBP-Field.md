# A fourfold window for the Dedekind prime sum

I started with the reciprocal cutoff in [SBP's progression remainder](https://github.com/kgrama/sbp-grh/blob/201df4c6a6e85eef4d6ba20620be91d34b1d2d2c/engine/P85n1_PrimeAbelCancel.v#L20-L37). I wanted to know how much of the field sum I could throw away and still detect a zero. Three readings at $X,X/2,X/4$ remove the unknown center **and every coefficient through $X/4$**. What remains is a positive weight on a finite interval. I proved in Lean that a zero in the open strip forces this weighted sum to miss its main term on arbitrarily late windows.

## The field reading

Let $K$ be any number field of degree $d$. I use the [rational norm coefficients](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/blob/fcb8fe0a5bb5a09d00a9979af4a7a9ed51f0bea0/stable-ports/validation/dottie-score/dedekind-mixed-theta/DedekindRationalLogDerivative.lean#L28-L49)

$$
\Lambda_K(p^j)=\log p\sum_{\mathfrak p\mid p,\ f_{\mathfrak p}\mid j} f_{\mathfrak p},
\qquad f_{\mathfrak p}=[\mathcal O_K/\mathfrak p:\mathbb F_p].
$$

I retain the ramified terms in this formula and set coefficients away from prime powers to zero. I write

$$
S_K(X)=\sum_{n\le X}\Lambda_K(n)\left(\frac1n-\frac1X\right),
\qquad R_c(X)=S_K(X)-\log X-c .
$$

Here and below $Z$ is any [Dedekind continuation](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/blob/fcb8fe0a5bb5a09d00a9979af4a7a9ed51f0bea0/stable-ports/lean-ideal73/FieldTarget.lean#L19-L23). Put $F(s)=(s-1)Z(s)$ with its removable value filled in. On $\Re s>3$ I get

$$
s(s-1)\int_1^\infty R_c(x)x^{-s}\,dx+1+cs
= \sum_n\frac{\Lambda_K(n)}{n^s}-\frac1{s-1}
= -\frac{F'(s)}{F(s)}.
$$

I use the integrated prefix formula twice, first for $\Lambda_K(n)/n$ at $s-1$, then for $\Lambda_K(n)$ at $s$. The difference of the scalar factors is $1/(s-1)-1/s=1/(s(s-1))$. The transforms of $\log x$ and $1$ give $1/(s-1)^2$ and $1/(s-1)$. [Lean checks this calculation](AbelOscillation.lean#L166-L201) on a half-plane where even the crude coefficient bound $|\Lambda_K(n)|\le dn$ suffices.

Suppose $R_c(x)=O(x^{\theta-1})$, $\theta<1$. The left side defines a holomorphic $A$ on $\Re s>\theta$. I continue the identity $F'=-AF$ there. Around a proposed zero $w$ take a local primitive $P'=A$. Then $(e^P F)'=0$ on the disk. A zero would make $F$ vanish on that disk and hence everywhere, contrary to $F(4)\ne0$. This is [the integrating factor proof](AbelOscillation.lean#L221-L276) and [its field application](FieldAbel.lean#L67-L105). I only divide by $F$ in the initial half-plane of absolute convergence.

## A whole interval with the same sign

Suppose $Z(w)=0$, $w\ne1$, and $0\le\theta<1$ with $\theta<\Re w$. For **every** $c\in\mathbb R$ and $B,D\ge0$, there are arbitrarily large integers $N$ for which one of the following holds throughout the indicated integer interval.

| Interval | Inequality at every integer $j$ in it |
|---|---|
| $[\max(1,N/2,N-DN^\theta),N]$ | $R_c(j)<-B j^{\theta-1}$ |
| $[N+1,N+1+DN^\theta]$ | $R_c(j)>B j^{\theta-1}$ |

I make no assertion that both signs recur. Taking $D=0$ gives $\limsup_{j\to\infty}j^{1-\theta}|R_c(j)|=\infty$.

To see why the interval matters, suppose both alternatives fail at every sufficiently large $N$. For $N\le x<N+1$ I can pick a lower reading $m\le x$ from the first interval and an upper reading $n\ge x$ from the second. I have $x\le4m$, $n-m\le (2D+1)x^\theta$ and $\log(n/m)\le (n-m)/m$. Since $S_K$ is nondecreasing, these two readings give

$$
|R_c(x)|\le4(B+2D+1)x^{\theta-1}.
$$

That contradicts the zero. [Lean verifies the brackets and signed runs](FieldAbel.lean#L112-L211). The estimate $O(X^{-1/2+\varepsilon})$ for every positive $\varepsilon$ on all sufficiently large **integer** cutoffs therefore implies the [field zero statement](FieldAbel.lean#L213-L240) by reflection. This implication even allows a different center for each exponent.

## The compact window

On $1\le n\le X$ define

$$
w_X(n)=
\begin{cases}
0 & n\le X/4,\\
2/X-1/(2n) & X/4<n\le X/2,\\
1/n-1/X & X/2<n\le X.
\end{cases}
$$

Both pieces are nonnegative. The [exact identity](AbelShell.lean#L166-L219) is

$$
H_K(X)=\sum_{n\le X}\Lambda_K(n)w_X(n)-\frac{\log 2}{2}
=R_c(X)-\frac32 R_c(X/2)+\frac12R_c(X/4).
$$

The weights $1,-3/2,1/2$ sum to zero. Their dot product with $(1,2,4)$ also vanishes. This cancels both the $1/n$ and $1/X$ contributions from all the early terms.

I extend $R_0$ by zero below $1$ and apply the three dilations to that extended function. Call the result $J$. It agrees with $H_K$ for $X>4$. This convention keeps the lower endpoint exact in the [Mellin calculation](AbelShell.lean#L19-L70). The multiplier is

$$
M(s)=(1-2^{1-s})(1-2^{-s}).
$$

For $H_K(X)=O(X^{\theta-1})$, $\theta<1$, I continue

$$
M(s)F'(s)=-\left(s(s-1)\int_1^\infty J(x)x^{-s}\,dx+M(s)\right)F(s)
$$

to $\Re s>\theta$. The two factors of $M$ can vanish only on $\Re s=1$ and $\Re s=0$ respectively. I divide **locally** around a proposed zero inside the strip. The same integrating factor argument applies there. Thus [a zero with $0<\Re w<1$ and $\Re w>\theta$ forces arbitrarily late violations](AbelShell.lean#L266-L309) of $|H_K(X)|\le B X^{\theta-1}$ for every $B$.

## Which rational primes remain

For the prime-only reading $P_K(X)$ I retain the same constant and restrict the sum to rational primes. [The degree bound](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/blob/fcb8fe0a5bb5a09d00a9979af4a7a9ed51f0bea0/stable-ports/validation/dottie-score/dedekind-mixed-theta/DedekindRationalLogDerivative.lean#L64-L73) gives $0\le\Lambda_K(n)\le d\Lambda(n)$. Since $0\le w_X(n)\le 2/X$ on the summation range,

$$
0\le H_K(X)-P_K(X)\le\frac{2d}{X}\big(\psi(X)-\vartheta(X)\big)
\le 2dC_\psi X^{-1/2}.
$$

I used [Lean's prime-power correction](AbelPrimeShell.lean#L36-L82) and [Mathlib's Chebyshev estimate](https://github.com/leanprover-community/mathlib4/blob/b19a33db3379b26e9dd8e640ee93c4f0548fca0a/Mathlib/NumberTheory/Chebyshev.lean#L635-L645). The same argument bounds the cost for any chosen subset of the higher powers. For a Galois field [the unramified prime contribution](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/blob/fcb8fe0a5bb5a09d00a9979af4a7a9ed51f0bea0/validation/dottie-score/dedekind-mixed-theta/DedekindGaloisSplitCells.lean#L98-L119) is $d\log p$ at a completely split prime and zero otherwise. The finitely many ramified primes themselves leave the moving window.

## What remains

For the field conclusion it suffices to prove $H_K(X)=O_{K,\varepsilon}(X^{-1/2+\varepsilon})$ for every $\varepsilon>0$ and all sufficiently large **real** $X$. By the preceding comparison I can replace $H_K$ by $P_K$. I can also restrict $X$ to integer squares. At fixed $n$ the extended weight, zero when $n>X$, is

$$
\max\left(0,\min\left(\frac1n-\frac1X,\frac2X-\frac1{2n}\right)\right).
$$

Its change for $0<X\le Y$ is at most $2(1/X-1/Y)$. Summing and applying Chebyshev gives $|P_K(Y)-P_K(X)|\le 2d(\log4+4)(Y-X)/X$. The next square is at distance at most $3\sqrt X$ for $X\ge1$. Thus [the precise remaining estimate](AbelSquareMesh.lean#L154-L182) is

$$
\forall\,0<\varepsilon\le1/2,\quad
\exists B\ge0,\quad\forall\text{ sufficiently large integers }k,\quad
\left|\sum_{k^2/4<p\le k^2}\Lambda_K(p)w_{k^2}(p)-\frac{\log 2}{2}\right|
\le B k^{-1+2\varepsilon}.
$$

For a zero with $1/2\le\theta<\Re w<1$, the same proof forces arbitrarily late square samples above $B(k^2)^{\theta-1}$ in absolute value for every $B\ge0$.

Controlling only powers of two or isolated good windows would leave a gap. The positive weights explain what survives truncation. They do not force the sum to stay close to $(\log 2)/2$.

I checked the linked Lean files with Lean 4.37.0 and Mathlib `b19a33db3379b26e9dd8e640ee93c4f0548fca0a`. The printed axiom sets contain only `propext`, `Classical.choice` and `Quot.sound`. The [dependency audit](SBP-Audit.md) separates the imported Dirichlet route from this proof. I give the Gaussian comparison and the discriminant $-23$ calculation [separately](SBP-Windows.md).
