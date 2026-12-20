# A uniform coefficient bound for the splitting field of X³ − X − 1

**Further results.** The [quartic count](Quartic.md) and [interpolation proof](Variation.md) raise the uniform height bound to $10^{1200}$ and give strict positivity in unrestricted degree for a separate class with up to 312 sign changes. The proof below establishes the earlier bound directly from arithmetic moments.

Let $W$ denote the splitting field over $\mathbb Q$. I use the [finite prime comparison](../PrimeComparison.md) with **no extra high monomial**. At stage $n$ let

$$
H_n(p)=G_W(p)-S_{W,2n}(p),\qquad
F(p)=G_W(p)-S_{W,\infty}(p).
$$

**Claim.** For every integer $n\ge0$ and every real polynomial $p=\sum_{i=0}^n p_i X^i$,

$$
|p_i|\le\min(n,10^{83})\quad\text{for every }i
\quad\Longrightarrow\quad H_n(p)>-1.
$$

In particular every [integer box](../CommonCutoff.md) through $n=10^{83}$ passes. At *every* later stage the result still applies to all rows of height at most $10^{83}$. By [reflection](../NilpotentCutoff.md) the two square-zero readings then satisfy $|L|<1+D$ for every partition. A separate consequence is $F(p)>0$ for every nonzero real polynomial of degree at most 32.

This is a written argument with outward-rounded ball arithmetic. It uses no zero-location assumption, tensor estimate or spectral height inequality. The computation is external to Lean. The height ceiling is finite. In particular this does not establish the arbitrarily late full boxes required by the field criterion or Liu's $C(T)=o(T)$ estimate.

The [weighted residual calculation](Residual.md) proves the height stated above. Sections 1 and 2 below give the construction and a preliminary bound at height $10^{31}$. The improvement compares the two series after clearing their denominators.

## Reproduce the calculation

I used Python 3.12 with `python-flint==0.9.0`. In an environment with that package installed run

```sh
python -B verification/liu-cylinder/research/hankel/s3-height/verify.py
```

[The verifier](verify.py) regenerates all inputs locally. It uses no tabulated zeros or downloaded prime data. All sign decisions use integers, rationals or strict interval inequalities. The decimals below identify intermediate results and are unnecessary for verification.

### What Lean checks

[ContractionExtension](ContractionExtension.lean) proves the contraction by applying the two quadratic bounds to $x+10Ax$ and $x-10Ax$. It derives the positive extension, the matching odd endpoint and the moment decay. [CoefficientBudget](CoefficientBudget.lean) bounds the finite double sum in every dimension and verifies the final rational budget. Run the [Lean 4.37 checker](../../../../lean437/README.md) with the [coefficient-height scope](../../../../lean437/scopes/coefficient-height.json).

[ResidualBudget](ResidualBudget.lean) proves the weighted-error transfer in `residual_floor` and the height $10^{83}$ budget for stages $n\ge11$ in `residual_height`. It takes the sequence error and finite prime tail as inputs.

The preliminary theorem `FieldTarget.CylinderThesis.Extension.bounded_height` takes an inner-product model, its block identities, coefficient envelope and one-sided tail estimate as inputs. The conversion of the interval matrices to this model, the analytic estimates and the computation of the field data are justified outside Lean. The theorem does not certify a numerical file.

## 1. From 66 moments to all degrees

Write $a=9/4$, $s=1/2+\sqrt{a-z}$ near $z=0$, and let $c_m$ denote the [logarithmic derivative coefficients](../Leading.md). Put

$$
D(w)=(1-aw)(1-2w)^2,\qquad
a_m=c_m-\tfrac{25}4c_{m+1}+13c_{m+2}-9c_{m+3}.
$$

Then $F(p)=\sum_{i,j}p_i p_j a_{i+j}$. Here $D(w)$ denotes the difference polynomial, distinct from the sum of diagonal readings in the reflection formula. I will use two facts checked below.

1. With $G=(a_{i+j})$ and $J=(a_{i+j+1})$ for $0\le i,j\le32$, the three matrices $G,G-10J,G+10J$ are positive definite.
2. For some $B$ with $B+a_0<5.20$ one has $|a_m|\le B\,10^{-m}$ for every $m\ge0$.

In $\mathbb R^{33}$ give the coordinate vectors the inner product with Gram matrix $G$. Define $A=G^{-1}J$. It is self-adjoint for this inner product. Apply $G-10J$ to $x+10Ax$ and $G+10J$ to $x-10Ax$, then add. The result is $2\|x\|_G^2-200\|Ax\|_G^2\ge0$. The columns give $Ae_i=e_{i+1}$ through $i=31$. Consequently

$$
b_m=\langle e_0,A^m e_0\rangle_G
$$

agrees with $a_m$ through $m=64$ by writing $m=i+j$ with $i,j\le32$. The extra equality at $m=65$ is $\langle e_{32},Ae_{32}\rangle_G=J_{32,32}$. Also $|b_m|\le a_0 10^{-m}$ and $\sum_{i,j}p_i p_j b_{i+j}=\|p(A)e_0\|_G^2\ge0$ in every degree.

For $h=\max_i|p_i|$, at most $m+1$ ordered pairs have sum $m$. Hence

$$
F(p)\ge -h^2(B+a_0)\sum_{m=66}^\infty (m+1)10^{-m}
\ge -4\cdot10^{-64}h^2.
$$

[The interval calculation](bounded_w.py) encloses the loss coefficient by $3.876\cdot10^{-64}$ from above. Nothing requires the omitted moments themselves to be positive.

## 2. Arithmetic input and regularization

The discriminant of the cubic is $-23$. Its splitting field has group $S_3$ and is the Hilbert class field of $\mathbb Q(\sqrt{-23})$. Thus $|d_W|=23^3$ and the signature is $(0,3)$. For the sign character use $\chi(j)=(j/23)$, the Legendre symbol. The standard representation has the weight-one form $\eta(\tau)\eta(23\tau)$ by [Dokchitser and Dokchitser, p. 1327](https://msp.org/ant/2013/7-6/ant-v7-n6-p02-s.pdf#page=4) and [Ng, Example 3.5.6](https://www.cs.uleth.ca/~nathanng/RESEARCH/phd.thesis.pdf#page=55).

Let $f(y)=\eta(iy/\sqrt{23})\eta(i\sqrt{23}y)$ and define three entire functions of $z$ by

$$
\begin{aligned}
P_0&=s(s-1)\pi^{-s/2}\Gamma(s/2)\zeta(s),\\
P_1&=(23/\pi)^{(s+1)/2}\Gamma((s+1)/2)L(s,\chi),\\
I&=\int_1^\infty (y^s+y^{1-s}) f(y)\,\frac{dy}{y}.
\end{aligned}
$$

The regular representation contains the trivial and sign representations once each and the standard representation twice. The Mellin transform of the weight-one form gives $I=(\sqrt{23}/(2\pi))^s\Gamma(s)L(s,\mathrm{std})$. Gamma duplication therefore identifies the completed Dedekind zeta function with $P_0 P_1 I^2/(2-z)$ up to a nonzero constant. The derivative in the arithmetic coefficients is in $x=a-z$, so

$$
Y=-P_0'/P_0-P_1'/P_1-2I'/I,\quad
[z^m]Y=c_m+2^{-m-1}.
$$

Primes here denote differentiation in $z$. Since $D(1/2)=0$, applying the difference to $Y$ gives exactly $a_m$. [The implementation](all_w.py) also computes $c_m$ directly from the logarithm of

$$
(\sqrt{23}/(2\pi))^s\Gamma(s)\zeta(s)L(s,\chi)I^2.
$$

It checks that the enclosures from both expressions overlap at every order through 68. It evaluates $L(s,\chi)$ as $23^{-s}\sum_{r=1}^{22}\chi(r)\zeta(s,r/23)$.

### Entire-function bounds

Write $\psi(y)=\sum_{j\ge1} e^{-\pi j^2 y^2}$ and $\phi(y)=\sum_{j\ge1} j\chi(j)e^{-\pi j^2y^2/23}$. The Jacobi transformation, the odd quadratic theta transformation with Gauss sum $i\sqrt{23}$, and the eta transformation give

$$
\begin{aligned}
P_0&=1+2(2-z)\int_1^\infty \psi(y)(y^s+y^{1-s})\,dy/y,\\
P_1&=2\int_1^\infty \phi(y)(y^{s+1}+y^{2-s})\,dy/y,\qquad
f(1/y)=y f(y).
\end{aligned}
$$

All three expressions are even in $s-1/2$ and entire in that variable, hence entire in $z$. On $|z|\le1024$, both $|s|$ and $|1-s|$ are less than 33. The following bounds suffice.

| Function | Upper bound on this disk |
| --- | ---: |
| $P_0$ | $1+4104\cdot16!$ |
| $P_1$ | $4\cdot 8^{17}16!$ |
| $I$ | $4\cdot32!$ |

For $P_0$ increase $y^{32}$ to $y^{33}$ on $y\ge1$ and bound the exponential by $e^{-j^2y^2}$. For $P_1$ use $\pi/23>1/8$. In both cases extend the individual absolute integrals to $(0,\infty)$ and apply $\int_0^\infty y^{33}e^{-b y^2}dy=16!/(2b^{17})$. Both $\sum j^{-34}$ and $\sum j^{-33}$ are less than 2.

Write $f(y)=\sum_{k\ge1}u_k e^{-v_k y}$ with $v_k=2\pi k/\sqrt{23}>k$. Euler's pentagonal theorem gives $|u_k|\le k$ by convolution of the two sparse products after removing the initial power of $q$. Thus $|I|\le 2\sum_{k\ge1} k\,32!/k^{33}<4\cdot32!$.

### Certified coefficients

I use $K=70$ coefficients, $N=128$ unit-circle nodes and $M=760$ Fourier terms at 1200-bit working precision. At every node the finite approximation to $I$ sums

$$
u_k\{\Gamma(s,v_k)v_k^{-s}+\Gamma(1-s,v_k)v_k^{s-1}\}.
$$

There $|s|,|1-s|<3$. From $\int_1^\infty y^2e^{-ky}dy\le5e^{-k}/k$, the tail at every node is bounded by $10e^{-M-1}/(1-e^{-1})$. The normalized inverse discrete Fourier coefficient at order $j<K$ also receives the true coefficients at $j+N,j+2N,\ldots$. Cauchy's estimate bounds their sum in absolute value by

$$
4\cdot32!\,1024^{-j}/(1024^N-1).
$$

The code adds both errors as ball radii. It compares the pentagonal coefficients through 760 with an independent multiplication of the local Artin factors. That finite cross-check uses the global identity cited above.

### Controlling all later coefficients

For a power series $V$ let $\|V\|_R=\sum |V_j|R^j$ with $R=10$. This norm is submultiplicative. For each of the three factors $P$, let $P_*$ contain the first $K$ coefficients and let $Q$ be the reciprocal of $P_*$ truncated to $4K$ coefficients. With the corresponding disk bound $B_P$ and $r=R/1024$, set

$$
T=B_P r^K/(1-r),\qquad T'=T(K+r/(1-r))/R.
$$

Cauchy's estimate gives $\|P-P_*\|_R\le T$ and $\|P'-P_*'\|_R\le T'$. The computed values of

$$
\delta=\|1-P_*Q\|_R+T\|Q\|_R
$$

are below $2\cdot10^{-124},\,4.1\cdot10^{-5},\,3.1\cdot10^{-104}$ in order. In particular each is strictly less than one. The geometric series for $(PQ)^{-1}$ gives

$$
\|P'/P\|_R\le
\frac{\|P_*'Q\|_R+T'\|Q\|_R}{1-\delta}.
$$

Summing with weights $1,1,2$ bounds $\|Y\|_R$. Take $B=(1+a/R)(1+2/R)^2\|Y\|_R$. This yields the asserted coefficient estimate and $B+a_0<5.20$. The three positive-definiteness checks use interval elimination without pivot swaps. The smallest pivots of $G,G-10J,G+10J$ all exceed $7.6\cdot10^{-164}$. A separate check verifies [the leading determinants](../Leading.md) through size 33.

## 3. Removing prime powers above the finite cutoff

For a prime ideal power set $t=k\log N\mathfrak q$. The generating function of the prime weights is

$$
E_t(z)=\frac{\exp(tu(z))}{\sqrt{9-4z}},\qquad
u(z)=\frac{3-\sqrt{9-4z}}2.
$$

On $|z|=1$ put $h=1-\Re z$. Since $\Re\sqrt{9-4z}\ge\sqrt{5+4h}$ and $\sqrt{13}+\sqrt5<6$, we have $\Re u(z)\le u(1)-h/3$. Also

$$
|D(\bar z)|=\sqrt{25/16+(9/2)h}\,(1+4h)
 \le(5/4)\exp(136h/25).
$$

For $t>2n$ and $n\ge10$, the decay in $h$ dominates. Extract the constant coefficient of $E_t(z)D(\bar z)p(\bar z)^2$ on the circle. Its absolute value is at most

$$
(\sqrt5/4)e^{t u(1)}\sum_i p_i^2
$$

by Parseval. This is exactly the quadratic prime response before multiplication by $\log(N\mathfrak q)e^{-2t}$.

Group prime ideal powers with the same norm $m$. Their log weights sum to at most $6\log m$ by the degree formula. Since $1-u(1)>3/5$, $\sqrt5/4<3/5$ and $\sum p_i^2\le n^2(n+1)$, the total omitted contribution is bounded above in absolute value by

$$
\frac{18}5 n^2(n+1)\sum_{m>e^{2n}}\frac{\log m}{m^{1+3/5}}
\le\frac{18}5\frac{100}{99}n^2(n+1)e^{-6n/5}
\left(\frac{10n}{3}+\frac{25}9\right).
$$

Integrate the decreasing summand from $\lfloor e^{2n}\rfloor\ge(99/100)e^{2n}$. The last expression decreases for $n\ge10$ since the ratio of polynomial factors is at most $(11/10)^4<e^{6/5}$. At 10 the strict inequality $e^3>20$ puts it below $65/72$. For $h\le10^{31}$, combining this with §1 gives $H_n(p)>-65/72-1/25>-1$. The [refined estimate](Residual.md#return-to-the-prime-cutoff) gives the stated bound for $h\le10^{83}$, still under $h\le n$.

## 4. Stages below 10

The zero row handles $n=0$. [The finite verifier](finite_w.py) sieves primes up to $\lfloor e^{18}\rfloor=65{,}659{,}969$. For an unramified rational prime $\ell$, the residue degree $f$ is the order of the Frobenius element. The sign is the quadratic character of $-23$. For even permutations, testing $X^\ell=X$ modulo the cubic distinguishes splitting from a three-cycle. The same polynomial test gives degree 3 at 2. At 23 inertia is generated by a transposition and its normalizer equals itself, giving $f=1$ and three primes. The resulting aggregate weights are $6\log\ell$ at $\ell^{kf}$ for $\ell\ne23$ and $3\log23$ at $23^k$.

At each cutoff accumulate the coefficients of $\sum \log(N\mathfrak q)e^{-2t}\exp(tu)$ through order $2n+3$ in $u$, substitute $u(z)$ and divide by $3-2u(z)$. Subtract from the logarithmic derivative in $x$ of the discriminant and gamma factor $23^{3s/2}(2\pi)^{-3s}\Gamma(s)^3$, then apply the same four-term difference. This gives the finite Hankel matrix $H$ of $H_n$.

For each $1\le n\le9$ interval elimination verifies $H+I/((n+1)n^2)$ positive definite. Every nonzero row of height at most $n$ therefore satisfies $H_n(p)>-\sum p_i^2/((n+1)n^2)\ge-1$. The zero row has gap zero. This completes the argument.
