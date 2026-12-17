# A finite prime comparison at s = 2

The input to prove is one upper bound on sums of prime ideal powers. The [pole calculation](Spectrum.md) and the results below identify it with the all-field statement. They leave that upper bound open.

## A fixed error of one

For each field $K$ and each finite real polynomial $p$, put $p_n=p+(2X)^n$ for $n>\deg p$. Use the gamma and discriminant contribution $G_K$ and the finite prime sum $S_{K,T}$ defined below. The condition is

$$
\text{For arbitrarily large }n,\qquad S_{K,2n}(p_n)\le G_K(p_n)+1.
$$

The same additive allowance works across all coefficients and degrees. Successful indices may depend on the lower polynomial. [statement_iff_unit_floor](SquarePrimeBump.lean) proves equivalence with ERH when the condition is imposed on every number field.

The key is the **order of the quantifiers**. Lean proves without a sign hypothesis that for each fixed $p$ and amplitude $s$,

$$
G_K(p+s(2X)^n)-S_{K,2n}(p+s(2X)^n)\longrightarrow F_K(p),
\qquad F_K(p)=Q_0((1-2X)p).
$$

Apply the proposed estimate with $s=1$ to every lower polynomial $rp$. The limit gives $r^2 F_K(p)\ge-1$ for all real $r$. This forces $F_K(p)\ge0$. A separately chosen constant for each polynomial could grow like $r^2$ and would lose this implication. Conversely, nonnegativity of $F_K$ gives the estimate eventually for each fixed polynomial.

## Definition of the two sides

Write $a=9/4$, $s(x)=1/2+\sqrt{x}$ near $x=a$, and let $g_K(x)$ be the field's discriminant and gamma factor at $s(x)$. Its exact normalization appears in [gamma_normalization](SquareFreshSeries.lean). Define

$$
b_m=\Re[z^m]\frac{g_K'}{g_K}(a-z),\qquad
(Db)_m=b_m-\frac{25}{4}b_{m+1}+13b_{m+2}-9b_{m+3}.
$$

Differentiate in $x$ first. For each prime ideal $\mathfrak q$ and exponent $k\ge1$ put $t=k\log N\mathfrak q$ and $\mu=\log(N\mathfrak q)e^{-2t}$. Take $u(z)=2-s(a-z)$, so $z=3u-u^2$ and $u(0)=0$. Define

$$
E_m(t)=[z^m]\frac{\exp(tu(z))}{3-2u(z)},\quad
P_m(t)=(DE(t))_m.
$$

[SquarePrimeResponse](SquarePrimeResponse.lean) gives the derivative recurrence. For $R_{0,r}=3^{-r}$ use $R_{m+1,r}=2rR_{m,r+2}+tR_{m,r+1}$, then $E_m=R_{m,1}/m!$. For $p(X)=\sum p_i X^i$ put

$$
G_K(p)=\sum_{i,j}p_i p_j(Db)_{i+j},\qquad
S_{K,T}(p)=\sum_{t\le T}\mu\sum_{i,j}p_i p_j P_{i+j}(t).
$$

[SquarePrimeComparison](SquarePrimeComparison.lean) gives an absolutely convergent sum and $F_K(p)=G_K(p)-S_{K,\infty}(p)$. The proof uses [the existing prime series](LiuNewtonPrimes.lean) at $s=2$ and the chain rule. The gamma side uses derivatives, so the proof has no Fourier inversion or numerical integration hypothesis. For comparison, the conventional explicit formula is given by [Belabas and Friedman, section 2, equation (1)](https://www.math.u-bordeaux.fr/~kbelabas/research/residue-arxiv.pdf#page=3).

## The tail bound

[SquarePrimeWeights](SquarePrimeWeights.lean) proves $E_m(t)\ge0$ for $t\ge0$. At $z=5/4$ the series sums to $e^{t/2}/2$. Bounding the positive and negative terms of the four-term difference separately gives

$$
|P_m(t)|\le 5e^{t/2}(4/5)^m.
$$

Let $C_K=5\sum_{\mathfrak q,k}\log(N\mathfrak q)e^{-(51/50)t}$, finite by absolute convergence. [SquarePrimeTail](SquarePrimeTail.lean) proves

$$
|S_{K,\infty}(p)-S_{K,T}(p)|
 \le C_K e^{-12T/25}\left(\sum_i |p_i|(4/5)^i\right)^2.
$$

For degree at most $n$ take $T=2n$. In the basis $1,2X,\ldots,(2X)^n$, write $p_i=2^i v_i$. Cauchy–Schwarz bounds the right side by $2C_K \rho^n\sum_i v_i^2$, where $\rho=(64/25)e^{-24/25}<99/100$. Consequently for every field and all sufficiently large $n$, **simultaneously for every vector**, the omitted terms have absolute value at most $(99/100)^n\sum_i v_i^2$. For the fixed-amplitude high monomial the squared size just increases by $s^2$ once $n$ exceeds the degree. The cutoff is logarithmic. It permits norms through $e^{2n}$, so the finite sums can still be large.

## One matrix of each size

With $0\le i,j\le n$ put
$$
M_{ij}^{(n)}=2^{i+j}\left((Db)_{i+j}-\sum_{t\le 2n}\mu P_{i+j}(t)\right)
 +(99/100)^n\delta_{ij}.
$$

[SquarePrimeMatrix](SquarePrimeMatrix.lean) proves ERH equivalent to $M^{(n)}$ being positive semidefinite at arbitrarily large $n$ for each field. Under ERH this holds at every sufficiently large $n$. For the reverse implication, pad any fixed polynomial with zero coefficients and let the two error bounds tend to zero. Neither direction requires nesting of the finite matrices as $n$ changes.

## Checking signs

For the constant polynomial, [SquarePrimeSigns](SquarePrimeSigns.lean) obtains

$$
P_0(t)=(106-327t+162t^2-18t^3)/972.
$$

In particular $P_0(\log 512)>0$, so this norm gives a negative term after subtraction. At every $t\ge10$ the constant polynomial gives a positive contribution after subtraction, while $p_t(X)=t-15X$ gives a negative one at the same prime ideal power. Each fixed prime ideal has arbitrarily late powers of this kind. The linear polynomial varies with $t$. This rules out a uniform sign cutoff based only on degree. Absolute tail control avoids any need for such a cutoff.
