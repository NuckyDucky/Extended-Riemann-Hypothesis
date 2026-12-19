# A split-prime inequality for the cubic of discriminant −23

*Working proof · 18 December 2026*

Write $\mathcal P$ for the primes at which $x^3-x-1$ has three distinct roots. Let $L$ be its splitting field. With the same fixed admissibility parameters as [Liu, Theorem 12.2](https://arxiv.org/pdf/2612.28560#page=42), I obtain the equivalence

$$
\boxed{\quad C(T)=o(T)\quad\Longleftrightarrow\quad
\sum_{\substack{p<n^4\\p\in\mathcal P}}(n^4-p)\log p
<\frac{n^6(n^2-2)}{12}
\quad\text{for every integer }n\ge2.\quad}
$$

The condition on the right can also be imposed only for sufficiently large integers. The proof gives the equivalent continuous version

$$
A(X):=\sum_{p\in\mathcal P}(X-p)_+\log p
<\frac{X^2}{12}-\frac{X^{3/2}}6\qquad(X>4).
$$

I have verified the strict inequality for **all real $4<X\le6\,250\,000$**. Beyond that, the estimate below isolates the contribution of any off-line zeros and bounds everything else with room to spare. I have not proved this inequality at all larger scales.

The weight is an integrated Chebyshev function, as in [Johnston, Theorem 1.2](https://arxiv.org/pdf/2201.06184#page=1) for rational primes. Here only the identity class of $S_3$ occurs. The fourth powers are motivated by [Liu, Theorem 12.3](https://arxiv.org/pdf/2612.28560#page=43). The proof uses neither an assumed zero location nor a tensor or spectral height inequality. The two implications below explain exactly where the zero question enters.

## Which paint survives

On the log cylinder use the one-sided weight

$$
q(v)=\mathbf1_{v\ge0}(e^{-v/2}-e^{-3v/2}).
$$

At $x=\log X$ the identity reading $\sum_{p\in\mathcal P}\log p\,q(x-\log p)/\sqrt p$ equals $A(X)/X^{3/2}$. The transform of $q$ is $1/[(z+1/2)(z+3/2)]$. It has no zero in $\Re z>0$. Unlike the positive average that annihilates the field zeros, this paint retains every growing mode. Its polynomial weight makes the arithmetic finite. The separate [square paint](Paint.md) gives another way to retain these modes.

## Removing all even powers exactly

Use the three functions $L_0=\zeta$, $L_1=L(s,\chi_{-23})$, $L_2=L(s,\mathrm{std})$ and $\zeta_L=L_0 L_1 L_2^2$. The classical weight-one model for $L_2$ and positive densities of the completed functions are in [the density calculation](PositiveAverage.md). In particular all nontrivial irreducible Artin factors here are entire, with no assumption about their zeros.

For $r=0,1,2,L$ define $\Lambda_r(n)$ by the Dirichlet series of $-L'_r/L_r$, using $L_L=\zeta_L$. Put

$$
R_{r,b}(Z)=\sum_{n\le Z}\Lambda_r(n)(1-(n/Z)^b),\quad
E_2(Y)=\frac{2R_{0,2}(Y)-R_{1,2}(Y)+R_{2,2}(Y)}3,\quad Y=\sqrt X .
$$

For unramified $p$ with Frobenius $g_p$, the coefficient of $\log p$ at $p^j$ in $R_{L,1}/6$ before weighting is $\mathbf1_{g_p^j=1}$. The identity

$$
\mathbf1_{g^2=1}=\frac{2-\mathrm{sgn}(g)+\mathrm{tr}_{\mathrm{std}}(g)}3
$$

shows that $E_2(Y)$ removes **all** the even powers, including every fourth and higher even power, with identical weights. At $23$ the three inertia-invariant traces are $1,0,1$. Hence each power has coefficient $1/2$ in $R_{L,1}/6$ and the even powers have coefficient $1$ in $E_2$. Pair each even power of $23$ with its preceding odd power, whose weight is larger. The resulting contribution is nonnegative. All remaining odd powers beyond the first at unramified primes are also nonnegative. This proves

$$
\boxed{\frac{A(X)}{X}\le \frac16 R_{L,1}(X)-E_2(\sqrt X).} \tag{1}
$$

There is no asymptotic error in (1).

## A bound that counts central zeros without assuming all zeros are central

Let $\Xi_L$ be the completed field zeta function with both poles removed. Up to a positive constant it is

$$
s(s-1)23^{3s/2}(2\pi)^{-3s}\Gamma(s)^3\zeta_L(s).
$$

This follows by multiplying the three completions with multiplicities $1,1,2$. Write $B_L(s)=\Xi_L'(s)/\Xi_L(s)$. For real $s\ge1$ the centered Hadamard product gives

$$
B_L(s)=\sum_\rho\Re\frac1{s-\rho}.
$$

The sum counts all nontrivial zeros with multiplicities. The completion has an even, positive bilateral Laplace density proportional to $k_0*k_1*k_2*k_2$ from [the earlier proof](PositiveAverage.md). Consequently there are no real zeros. Cauchy–Schwarz gives $(\log\Xi_L)''\ge0$ on the real axis. Reflection and this monotonicity give

$$
\sum_\rho\Re\frac1{\rho}=B_L(1)\le B_L(3/2)<4/3,\qquad
\sum_\rho\Re\frac1{\rho+2}=B_L(3)<4.
$$

For the second strict inequality drop the negative Euler terms in the logarithmic derivative and use $\psi(3)=3/2-\gamma_E$ and $\gamma_E>1/2$. For the first, at $s=3/2$ the elementary part is

$$
\frac83+\frac32\log23-3\log(2\pi)
+3(2-\gamma_E-2\log2).
$$

Subtract $6\log p/(p^{3f_p/2}-1)$ for every unramified $p\le1000$ with residue degree $f_p=1,2,3$ according to whether the cubic has $3,1,0$ roots. At $23$ subtract $3\log23/(23^{3/2}-1)$. All omitted terms decrease the answer. The [integer certificate](split_certificate.py) gives the upper bound $1.325590461077687312$, using $\pi>3.14$, $\gamma_E\ge H_{1000}-\log1001$ and outward rational rounding. Here $\psi$ is the digamma function and $\gamma_E$ is Euler's constant.

Every term in the sum at $3/2$ is positive. Thus the zeros **actually** on the line satisfy

$$
\sum_{\rho=1/2+it}\frac1{1+t^2}<\frac43,\qquad t^2>\frac12 .
$$

The second assertion uses the conjugate pair and absence of real zeros. This argument allows other zeros anywhere in the open strip.

## The explicit remainder

Write $Z_{r,b}^{\rm off}(X)=\sum_{\Re\rho\ne1/2} b X^\rho/[\rho(\rho+b)]$ over the nontrivial zeros of the indicated factor, with multiplicity. Define

$$
\mathcal O(X)=-\frac16 Z_{L,1}^{\rm off}(X)
+\frac{2Z_{0,2}^{\rm off}(Y)-Z_{1,2}^{\rm off}(Y)+Z_{2,2}^{\rm off}(Y)}3,\qquad Y=\sqrt X .
$$

The sums are real by conjugacy and absolutely convergent. I prove, unconditionally, for $X\ge50^4$,

$$
\boxed{\displaystyle
\frac{A(X)}{X}\le\frac X{12}-\frac{19}{90}\sqrt X
+\frac{16}{9}X^{1/4}+3+\frac16\log X+\mathcal O(X).
} \tag{2}
$$

Here $19/90=4/9-7/30$. The square term provides the $4/9$. Even the absolute value bound for every central field oscillation together costs at most $7/30$.

### Checking the explicit formula

I use $u=\log Z$, $b=1$ or $2$, and the Laplace factor $b/[s(s+b)]$ of $(1-e^{-bu})\mathbf1_{u\ge0}$. For each completed function $d_r L_r$, the identity $-L_r'/L_r=d_r'/d_r-(d_r L_r)'/(d_r L_r)$ and the centered Hadamard product give the following contributions to $R_{r,b}$.

* Each nontrivial zero contributes
  $$
  -\frac{bZ^\rho}{\rho(\rho+b)}+\frac1\rho-\frac{Z^{-b}}{\rho+b}.
  $$
  This follows by integrating $-e^{\rho v}(1-e^{-b(u-v)})$ on $0\le v\le u$. Pair conjugates for the constant terms.
* The three logarithmic derivatives of $d_r$ are, respectively,
  $$
  \frac1{s-1}+c_0+\sum_{k\ {\rm even}}P_k(s),\qquad
  c_1+\sum_{k\ {\rm odd}}P_k(s),\qquad
  -\frac1s+c_2+\sum_{k\ge1}P_k(s),
  $$
  where $k$ is positive, $P_k(s)=1/k-1/(s+k)$, $c_0=-(\log\pi+\gamma_E)/2$, $c_1=(\log(23/\pi)+\psi(1/2))/2$ and $c_2=c_0+c_1=\log(\sqrt{23}/(2\pi))-\gamma_E$. These expansions follow from the [digamma series](https://dlmf.nist.gov/5.7#E6).
* A constant $c$ contributes $c(1-Z^{-b})$. The terms $1/(s-1)$ and $-1/s$ give $bZ/(b+1)-1+Z^{-b}/(b+1)$ and $-u+(1-Z^{-b})/b$, respectively. Each $P_k$ gives
  $$
  \frac b k\int_0^u e^{-kv-b(u-v)}\,dv\in[0,b/k^2].
  $$

These formulas can be verified by taking Laplace transforms on $\Re s>1$. After conjugate pairing the zero terms are bounded by $O((1+Z)/(1+|\Im\rho|^2))$ for large ordinates. The product has order at most one and the inverse gamma series is bounded by a convergent sum. Thus the transforms can be taken term by term and uniqueness gives the identities, also at the continuous endpoints.

### Bounding the parts

For a central zero put $v=t^2>1/2$. The bounds

$$
\frac{1+v}{\sqrt{(v+1/4)(v+9/4)}}\le\frac{21}{20},\qquad
\frac{2(1+v)}{\sqrt{(v+1/4)(v+25/4)}}\le2
$$

follow by squaring. Hence in $R_{L,1}/6$ the central oscillations cost at most $(21/20)(4/3)\sqrt X/6=7\sqrt X/30$. In $E_2(Y)$ the absolute coefficient of each factor is at most $2/3$ times its multiplicity in $\zeta_L$. The central oscillations cost at most $(2/3)\cdot2\cdot(4/3)\sqrt Y=16\sqrt Y/9$.

In $R_{L,1}$ the remaining contributions after the main term $X/2$ and oscillatory terms are at most

$$
-1+\frac1{2X}+3c_2(1-X^{-1})-2\log X+2(1-X^{-1})
+3\sum_{k\ge1}k^{-2}+\frac43<0 .
$$

Here I discarded the negative shifted zero constants. In $E_2(Y)$ the main term is $4Y/9$. The combined gamma series contains just the even $k$ series with positive coefficient one, since $2\mathbf1_{2\mid k}-\mathbf1_{2\nmid k}+1=3\mathbf1_{2\mid k}$. Its constant is $c_0$. The remaining contributions after the main and oscillatory terms are bounded below by

$$
-\frac23+c_0-\frac13\log Y-\frac49-\frac4{Y^2}
>-3-\frac13\log Y .
$$

The negative $1/\rho$ contribution can come only from the sign factor, whose sum is bounded by the full field sum. The negative shifted constants are bounded using $B_L(3)$. These bounds hold for $Y\ge2500$ and prove (2) by (1). As $19/90-1/6=2/45$, and

$$
\frac{16}{9n}+\frac{3+(2/3)\log n}{n^2}<\frac2{45}\qquad(n\ge50),
$$

the upper bound in (2) excluding $\mathcal O(X)$ is strictly smaller than $X/12-\sqrt X/6$.

## Finite verification

The [standalone certificate](split_certificate.py) sieves through $50^4$, testing $x^p=x$ modulo the cubic over $\mathbb F_p$ with a discriminant prefilter. The identity holds exactly for three distinct roots. For $p\le1000$ direct enumeration cross-checks the polynomial test. Every log enclosure uses binary scaling and the series $2\operatorname{atanh}((x-1)/(x+1))$ on $1\le x\le2$ with a geometric tail. All sign decisions use integers.

Let $F_*(X)=X^2/12-X^{3/2}/6$. At each $X=k^2$ for $4\le k\le2500$ the certificate proves $F_*(X)-A(X)>(2k+1)^2/48$. Since $A$ is convex and $F_*''\le1/6$, the chord of $F_*$ exceeds $F_*$ by at most $(2k+1)^2/48$ on $[k^2,(k+1)^2]$. This proves the strict comparison throughout those intervals. For $4<X<16$ the sum is zero. [Checks and scope](Checks.md).

## Closing the equivalence and identifying the open step

If $C(T)=o(T)$, the converse direction of Liu's analytic criterion excludes off-line zeros of $\zeta_L$. All factor zeros are field zeros. Thus $\mathcal O(X)=0$, and (2) with the finite check proves the continuous bound. This implication does not use a theorem supplying $C(T)=o(T)$.

Conversely, suppose just the eventual fourth-power bound. By convexity, interpolating $A$ between $n^4$ and $(n+1)^4$ gives $A(X)\le X^2/12+O(X^{3/2})$, since the square of the gap is $O(X^{3/2})$. Put $D(x)=e^{-3x/2}A(e^x)-e^{x/2}/12$. It is bounded **above** on $[0,\infty)$. For $\Re z>1/2$ its Laplace transform is

$$
\frac{\sum_{p\in\mathcal P}(\log p)p^{-1/2-z}}{(z+1/2)(z+3/2)}
-\frac1{12(z-1/2)}.
$$

The numerator is $-\frac16(\zeta_L'/\zeta_L)(1/2+z)$ up to a term holomorphic for $\Re z>0$ from prime powers and ramification. The real pole at $1/2$ cancels. No other positive real singularity is possible by the positive densities. At a nonreal field zero $1/2+z$ with $\Re z>0$ the residue would be $-m/[6(z+1/2)(z+3/2)]\ne0$. Apply the real-singularity argument of [Liu, Lemma 7.1](https://arxiv.org/pdf/2612.28560#page=26) to a constant upper bound minus $D$. Its Laplace transform must converge throughout $\Re z>0$, ruling out all such poles. Reflection excludes the other side. By the explicit-formula direction of Liu's Theorem 12.2 and known Artin holomorphy for this $S_3$ field, this even gives $C(T)=O(1)$.

The remaining arithmetic question is to establish the upper bound for large $n$ **without first excluding off-line zeros**. Formula (2) bounds the other contributions and leaves their exact missing term visible. It is not a proof that this term is small.
