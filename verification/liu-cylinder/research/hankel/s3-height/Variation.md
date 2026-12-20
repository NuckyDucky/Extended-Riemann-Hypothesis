# What a failing polynomial would have to look like

*Nick Scott · 19 December 2026*

Let $W$ be the splitting field of $X^3-X-1$. Write $h(p)$ for the largest absolute coefficient of a real polynomial, $H_n=G_W-S_{W,2n}$ for the finite prime comparison and $F=G_W-S_{W,\infty}$ for its limit. I use the [original normalization](README.md) and the [count through ordinate 4096.5](Quartic.md).

## Two bounds

1. For every $n\ge0$, every $\deg p\le n$ with $h(p)\le\min(n,10^{1200})$ satisfies $H_n(p)>-1$. The sign pattern is arbitrary. In fact $F(p)\ge-1/20$ for $h(p)\le10^{1200}$ in any degree.
2. For any nonzero real polynomial with **at most 312 changes of coefficient sign**, $F(p)>0$, with no bound on degree or coefficient size. Ignore zero coefficients. The same strict result holds after multiplication by any nonzero polynomial with nonnegative coefficients and any number of the outside factors described below. For the finite reading one still uses $\deg p,h(p)\le n$.

Both conclusions use one interpolation calculation. In particular, an integer row failing at some stage must have coefficient height greater than $10^{1200}$ and at least 313 sign changes. In degree at most $4408$ it must also have **at least 313 polynomial roots**, counted with multiplicity, in
$$
 \{z:\Re z>0,\quad |z|<1\}.
$$
These are roots of the test polynomial. The argument does not establish a zero-free half-strip at arbitrary ordinates for the field.

I use the field factorization and functional equation, positive rational readings at two offsets and the explicit prime tail. There is no zero-location assumption or input from a tensor or spectral height inequality. The analytic implications and interpolation proof are written. The interval computation is external to Lean.

## 1. The known and unknown parts of the reading

For a nontrivial zero $\rho=1/2+v+i\gamma$ define
$$
 \lambda=\frac{1}{9/4-(\rho-1/2)^2},\qquad
 w(\lambda)=\lambda(1-9\lambda/4)(1-2\lambda)^2.
$$
By the [four-term difference](../Spectrum.md), with the two conjugate ordinates combined,
$$
 F(p)=\sum_{\gamma>0}\Re\{w(\lambda)p(\lambda)^2\}.
$$
Every zero is counted with field multiplicity. The quartic count excludes real zeros. For fixed $p$ this series is absolutely convergent. On the line, $0<\lambda<4/9$ and $w(\lambda)>0$.

Put $H=4096$, $r=H^{-2}$. Let $E$ be the sum up to $\gamma=H$, a sum of nonnegative squares. Every remaining term has $|\lambda|\le\gamma^{-2}$, $|\Im\lambda|\le\gamma|\lambda|^2\le|\lambda|^{3/2}$ and $\Re\lambda/|\lambda|\ge1-H^{-2}$ by $|v|\le1/2$. Since $|w/\lambda-1|\le7r$,
$$
 \Re w>0,\qquad |w|^2/\Re w\le1.001/\gamma^2.
$$
Completing the square, with $w=A+iB$ and $p(\lambda)=X+iY$, gives
$$
 \Re(wp(\lambda)^2)=\frac{(AX-BY)^2}{A}-\frac{|w|^2}{A}Y^2.
$$
Thus I only have to bound the imaginary part. In particular
$$
 F(p)\ge E-M\sup_{\gamma>H}|\Im p(\lambda)|^2,\qquad
 M=1/400.
 \tag{1}
$$

### The tail mass in (1)

Put $a=1024$ and $s=1/2+a$. The completed logarithmic derivative of the field is
$$
 B(s)=1/s+1/(s-1)+\tfrac32\log 23-3\log(2\pi)+3\Psi(s)
             +\zeta_W'(s)/\zeta_W(s).
$$
Here $\Psi$ denotes the digamma function. Pair opposite zeros as in the quartic calculation. Taking real parts gives
$$
 \frac{B(s)}{2a}=\sum_{\gamma>0}\Re\frac{1}{a^2-(v+i\gamma)^2}.
$$
The Euler contribution is bounded in absolute value by $6(2^{1-s}+2^{2-s}/(s-2))$, using $\log n\le n$ and the integral test. Subtract $1/(a^2+\gamma_+^2)$ for each known positive zero through $H$ with upper bracket endpoint $\gamma_+$, counting the standard factor twice. Each high term is at least $0.999/(a^2+\gamma^2)$ since $|2v\gamma|/(a^2+\gamma^2-v^2)\le1/H$. Multiply the remaining upper bound by $(1001/999)(1+a^2/H^2)$. The verifier obtains
$$
 1.001\sum_{\gamma>H}\gamma^{-2}<0.002205<1/400.
$$

## 2. Interpolation with few sign changes

Take $N=313$ distinct positive nodes $x_i>r$ from the counted part. In each set they come from disjoint intervals of ordinates and satisfy $u_i=r/x_i\le0.92$. Write
$$
 L_i(z)=\prod_{j\ne i}\frac{z-x_j}{x_i-x_j},\qquad B_i=|L_i(0)|.
$$

**Sparse cardinal polynomials.** Fix any $N$ nonnegative integer exponents. Evaluation on the nodes is invertible on their span. A nonzero polynomial in the span would have at most $N-1$ sign changes and therefore could not vanish at all $N$ positive nodes. The cardinal polynomial for node $i$ vanishes at the other $N-1$ nodes. Divide out those linear factors. Each division reduces the number of sign changes by at least one by the multiplication step of Descartes' rule. The remaining quotient has all its nonzero coefficients of one sign. Consequently this cardinal polynomial is
$$
 L_i(z) q_i(z)/q_i(x_i)
$$
for some nonzero $q_i$ with nonnegative coefficients. Pad a smaller support to $N$ exponents.

**Arbitrarily many terms.** Suppose $f$ has at most $N-1$ sign changes. Fix a complex evaluation point, any fixed real polynomial multiplier and either sign of the imaginary part. This is a real linear functional of $f$. If the support is larger than $N$, choose a nonzero polynomial $h$ supported there with $h(x_i)=0$ for every $i$. Descartes forces at least $N$ sign changes in $h$. On its nonzero positions its signs can therefore neither agree everywhere with those of $f$ nor disagree everywhere. The closed interval of $t$ preserving all weak coefficient signs of $f+th$ has two finite endpoints, one of each sign. Choose the endpoint where the functional does not decrease. At least one coefficient disappears, no node value changes, and the remaining sequence has no additional sign changes. Iterate. This proves that any common upper bound for the sparse evaluations, expressed in the node values, holds for the full polynomial.

I apply the reduction to $p=f g d$ with $g$ a nonzero polynomial with nonnegative coefficients. After interpolation, $g q_i$ has nonnegative coefficients. Dividing by its value at $x_i$ expresses it as a convex combination of $(z/x_i)^k$. The argument also covers convergent nonnegative power series on a neighborhood of all nodes and of the closed disk of radius $r$. One can take partial sums first.

### Outside factors

Let $d$ be a nonzero real polynomial with every root $\alpha$ satisfying $|\alpha|\ge1$ and
$$
 \sum_{\alpha}|\alpha|^{-1}\le m,\qquad m=4096,
$$
with multiplicity. It can have degree greater than $m$. Normalize at $x_i$. For $|z|\le r$ put $D_i=((1+r)/(1-x_i))^m$. Then
$$
 |d(z)/d(x_i)|\le D_i,\qquad
 |\Im(d(z)/d(x_i))|\le m D_i|\Im z|.
$$
For a root put $c=1/|\alpha|$. The corresponding modulus ratio is at most $(1+rc)/(1-x_i c)$. To justify the exponent $m$, note that $\log(1+rc)-\log(1-x_i c)$ is convex on $[0,1]$ since $x_i>r$, and vanishes at zero. Bound it by its chord and sum. For the second inequality telescope the products at $z$ and $\bar z$, using reality of the full polynomial. Each changed factor costs at most $2c|\Im z|/(1+rc)$ times its previously used modulus bound. This proves both estimates.

## 3. From a complex value to real samples

For an unknown $z=\lambda$ put $t=|z|/r$, so $0<t\le1$. Write
$$
 d_j(t)=1-0.99u_jt,\quad P_i(t)=\prod_{j\ne i}d_j(t),\quad
 A_i(t)=mr+\sum_{j\ne i}\frac{u_j}{d_j(t)}.
$$
The angular bound in $1 gives $|1-z/x_j|\le d_j(t)$ by squaring both sides. Also $|\Im z|/r\le t^{3/2}/H$. For a normalized monomial of degree $k$ in the cardinal representation, telescope the product at $z$ and $\bar z$. The linear factors contribute $\sum_{j\ne i}u_j/d_j(t)$, the monomial contributes $k/t$ and the outside factor contributes $mr$. Thus
$$
 |\Im p(z)|\le \frac{t^{3/2}}{H}\sum_i b_i(t)|p(x_i)|,
 \qquad
 b_i(t)=B_i D_i P_i(t)
       \max_{k\ge0}\left(A_i(t)+\frac{k}{t}\right)(u_i t)^k.
 \tag{2}
$$
For $k\ge12$ the ratio of consecutive terms is at most $(13/12)0.92<1$. Only the integers 0 through 12 are needed. This estimate uses the distance of $z$ from the positive real axis. A bound by the full modulus discards precisely that information.

### Averaging 64 choices of nodes

I average (2) over the 64 sets in the verifier. Index the union by certified brackets, retaining the factor label. Let $\bar b_i$ be the average with zero for each set which omits $i$. Let $m_i=1,1,2$ according to the factor. A bracket can reappear in many sets. In the following inequality its contribution to $E$ is used only once. Distinct brackets from one factor select distinct zeros, and coincidences across factors carry their separate multiplicities. Cauchy–Schwarz gives
$$
 \left(\sum_i\bar b_i(t)|p(x_i)|\right)^2
 \le E\sum_i\frac{\bar b_i(t)^2}{m_i w(x_i)}.
$$

[variation_w.py](variation_w.py) checks
$$
 \sup_{0<t\le1}\frac{M t^3}{H^2}
      \sum_i\frac{\bar b_i(t)^2}{m_i w(x_i)}
 \le \frac{699861}{10^6}<\frac45.
 \tag{3}
$$
For $p=f g d\ne0$ the sum $E$ is positive. The polynomial $f$ cannot vanish at all 313 nodes of even one set, $g$ is positive there and $d$ does not vanish there. Equations (1)–(3) prove $F(p)\ge E/5>0$.

### Two ways to use this freedom

- If any of the first 4096 repeated partial sums of the coefficient sequence has at most 312 sign changes, the result applies. Continue the original sequence by zeros forever before taking partial sums. For order $j$ apply the reduction to the Taylor polynomials of $p/(1-X)^j$ and use $d=(1-X)^j$. Pass to the limit in the finite node values and in each complex evaluation. For strict positivity, the power series cannot vanish at all the nodes. The argument just below proves this.
- Suppose $\deg p\le4408$. Every real root $\le0$ and every conjugate pair of nonpositive real part contributes a factor with nonnegative coefficients after normalization. Put these factors in $g$. If at most 312 remaining roots have modulus below one, put them in $f$. Move further outside conjugate pairs into $f$ as long as they fit, then fill with outside real roots as far as possible. There are at most 4096 remaining roots for $d$. Indeed if 312 slots fill the conclusion follows by subtraction. If one slot is left and only pairs remain, at most 4097 roots remain and their number is even. If at least two slots are left no roots remain. This proves the root restriction stated at the start.

For the first bullet one can use a simpler positivity argument specific to the rational series here. If $p$ is nonzero, then $p/(1-X)^j$ has finitely many zeros in $(0,1)$. If it vanishes at $s$ distinct such points, its coefficient sequence has at least $s$ changes. To see this, remove the initial power of $X$ and argue by induction on the number of changes. With no changes the series is nonzero at positive arguments. Otherwise pick a noninteger $c$ between the last exponent of the first nonzero sign block and the first exponent of the next block. For the series $q$ the coefficients of $Xq'-cq$ have one fewer change. Rolle's theorem applied to $X^{-c}q$ produces at least $s-1$ distinct zeros of $Xq'-cq$. This proves the assertion and supplies the same positivity for all the partial-sum cases.

## 4. Arbitrary coefficient signs

For $h=h(p)$ write the ordinary Lagrange interpolant on one set as $L$. The divided difference formula gives
$$
 |p(z)-L(z)|\le
 \frac{h}{1-r}\prod_{i=1}^{313}\frac{x_i}{1-x_i}.
 \tag{4}
$$
Indeed, for $X^\ell$ the divided difference at the 313 nodes and $z$ is zero below degree 313, and otherwise equals the complete homogeneous polynomial of degree $\ell-313$ in these arguments. This follows by taking coefficients of the divided difference of $1/(1-TX)$, namely $T^{313}/((1-Tz)\prod_i(1-Tx_i))$. Take absolute values, sum all degrees, and use $|z-x_i|\le x_i$.

The product of $1/x_i-1$ exceeds $10^{1200}$ on every set. If $h\le10^{1200}$ the right side of (4) is at most $1/(1-r)$. The interpolant satisfies (2) just by taking the constant quotient at every node. This time average the *bounds* for the interpolants, whose node values are exactly those of $p$. The same calculation gives
$$
 F(p)\ge E-\left(\sqrt{4E/5}+\frac{\sqrt M}{1-r}\right)^2\ge-1/20.
$$
For the last step use $(s+e)^2\le5s^2/4+5e^2$ and $M/(1-r)^2\le1/100$.

The [finite prime tail and small stages](README.md#4-stages-below-10) complete the transfer. For $n\ge10$, $\deg p,h(p)\le n$, the absolute cost of replacing $F$ by $H_n$ is less than $65/72$. For $n<10$ the existing interval elimination covers the whole box. Thus in both stated classes $H_n(p)>-1$.

## 5. Audit of the arithmetic

Run from this directory with `python-flint==0.9.0` and Python 3.12.

```sh
python -B variation_w.py
python -B finite_w.py --max-stage 9
```

The first command calls [quartic_w.py](quartic_w.py) to generate all node enclosures. The [seed brackets](knots.json) only select among the signs independently recomputed in this run. Changing them can spoil the inequality. It cannot put an uncertified bracket into the sum. The check uses 64 sets of 313 nodes, with 1303 distinct brackets in their union.

For an ordinate bracket $[a/768,b/768]$ put $Q=4\cdot768^2$, $l_i=9\cdot768^2+4a^2$, $h_i=9\cdot768^2+4b^2$. Then $Q/x_i\in[l_i,h_i]$. In increasing order of ordinate, the bounds used by the program are
$$
 B_i\le\prod_{j<i}\frac{l_i}{l_i-h_j}
          \prod_{j>i}\frac{h_i}{l_j-h_i},\qquad
 w(x_i)\ge \frac{Q}{h_i}
       \left(1-\frac{9Q}{4l_i}\right)
       \left(1-\frac{2Q}{l_i}\right)^2.
$$
The first inequality follows by monotonicity of each ratio in both variables. The endpoints need only be separated within one set. The outside multiplier uses $x_i\le Q/l_i$.

I divide $[0,1]$ into 32 closed bins $[a,b]$. To bound $P_i(A_i+k/t)(u_it)^k$, first expand $P_i A_i$ as a sum of products, each omitting the factor canceled by its denominator. Bound all product factors at the left endpoint with lower bounds on $u_j$, and use upper bounds on $u_j$ for linear numerators. Equivalently, multiply these upper product factors and divide out exactly the one omitted in each summand. The term with $k/t$ is zero for $k=0$. Otherwise it contains $t^{k-1}$. All remaining powers of $t$ are nonnegative and use the right endpoint. This also treats the first bin without dividing by zero. The worst bin was $[11/32,12/32]$.

For this part all operations after the upper bound for $M$ use integers. Positive intermediate bounds are rounded up on a scale of $10^{25}$. The final loss is rounded up in millionths. The verifier rejects a loss above $4/5$. The observed value 699861 in millionths is a bound, with slack to that threshold.

[AnchorVariation.lean](AnchorVariation.lean) proves that one node must detect a nonzero polynomial with fewer sign changes than nodes and that the indicated quotient has zero sign variations. [AnchorBudget.lean](AnchorBudget.lean) checks the square completion, radial inequality, reduction to the first 13 monomial indices, endpoint budget and allocation of real roots and conjugate pairs. [QuarticProbe.lean](QuarticProbe.lean) checks the rational probe. Use the [Lean 4.37 checker](../../../../lean437/README.md) with [scope `quartic-probe`](../../../../lean437/scopes/quartic-probe.json). The polynomial interpolation, analytic identities, finite arithmetic enclosures and their identification with the field remain written or computational steps.

## What is still needed

For the [cofinal criterion](../AdaptiveHeight.md) a fixed failing integer polynomial would persist at every sufficiently late stage. These bounds remove large classes of possible witnesses. The number of allowed sign changes and the coefficient ceiling in the first result are still fixed. A proof for arbitrary late full boxes must also control the remaining polynomials, or supply a different successful test at sufficiently many stages. No estimate for Liu's full optimal constant follows from this finite verification alone.
