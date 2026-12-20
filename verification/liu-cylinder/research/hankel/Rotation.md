# A sum of squares at Liu's cutoff

*Nick Scott · 19 December 2026*

I can recover the distance of the furthest zeros from the critical line by computing a finite sum of squares. I use the same log cutoff $T$ for the prime powers as for the exponent. I do not need the location of any zero to choose the scale, the degree or the weights. The bound for unbounded $T$ remains open.

Fix a number field $K$. Let $T$ tend to infinity through real values and count zeros with multiplicity. Write $\alpha_K=\sup_\rho |\Re\rho-1/2|$ over the nontrivial zeros of $\zeta_K$. My result is
$$
\boxed{\displaystyle \lim_{T\to\infty}\frac{\log(1+\mathcal E_K(T))}{T}=\alpha_K^2 .}
\tag{1}
$$
If $\alpha_K=0$ the reading tends to zero. If $\alpha_K>0$ the growth is exponential at every sufficiently large cutoff. Thus $\mathcal E_K(T)\le1$ at arbitrarily large $T$ suffices. The dyadic choices $T=n\log 2$ suffice too.

For the splitting field $W$ of $X^3-X-1$ use Liu's fixed admissible width and prime exclusion for $W/\mathbb Q$. This gives
$$
\lim_{T\to\infty}\sqrt{\frac{\log(1+\mathcal E_W(T))}{T}}
=\lim_{T\to\infty}\frac{\log(1+C_2(T))}{T}
=\lim_{T\to\infty}\frac{\log(1+C(T))}{T}.
\tag{2}
$$
I use [Liu's Corollary 12.4](https://arxiv.org/pdf/2612.28560#page=45) only at this step. The two alternatives at exponent zero in [Theorem 12.2](https://arxiv.org/pdf/2612.28560#page=42) must be kept distinct. For $W$ the nontrivial irreducible Artin functions are entire. The sign character is quadratic, and the standard representation is induced from a nontrivial character of $A_3$. Consequently $C(T)=o(T)$ here is equivalent to the recurring bound above. Equation (2) alone would not distinguish linear growth from bounded growth in the general case.

## 1. The arithmetic calculation

Take $T\ge 9$, $R=\sqrt{T}/2$ and $d=\lfloor R^4\rfloor$. Let $s(x)=1/2+\sqrt{x}$ near $x=R^2$. Write $g_K(x)$ for the discriminant and gamma factor of the completed Dedekind function at $s(x)$, just as in [PrimeComparison](PrimeComparison.md). I include the pole correction explicitly. Put $x=R^2(1-Z)$, and form the coefficients through order $d$ of
$$
\begin{aligned}
F_T(Z)&=\frac1{x-1/4}+\frac{g_K'}{g_K}(x)
-\sum_{t=k\log N\mathfrak q\,\le T}
 \frac{\log N\mathfrak q}{2\sqrt{x}}
 e^{-(1/2+\sqrt{x})t},\\
a_l&=[Z^l] F_T(Z).
\end{aligned}
\tag{3}
$$
The prime sum runs over prime ideals $\mathfrak q$ and integers $k\ge1$, counting a term at equality. The derivative is in $x$. The coefficients are real. Using $\ell_T(X^l)=a_l$, put
$$
 B_j=\ell_T\bigl(X^{d-j}(1-X)^j\bigr)
     =\sum_{r=0}^j(-1)^r\binom jr a_{d-j+r},
\qquad
 \mathcal E_K(T)=\sum_{j=0}^d\binom{2d}{2j}B_j^2 .
\tag{4}
$$
The power of the finite shift needed in the difference in (4) is at most $d$. On the $d+1$ stored moments this shift is nilpotent. There is no search over lists or polynomials in (3)–(4).

There is also a rotation calculation. Set $Q_0=1$, $Q_1=2X-1$, $Q_{k+2}=2(2X-1)Q_{k+1}-Q_k$. Then for **any** real moment list,
$$
 \mathcal E_K(T)=4^{-d}\sum_{k=-d}^d
 \binom{2d}{d+k}\ell_T(Q_{|k|})^2 .
\tag{5}
$$
Indeed, substitute $X=\cos^2\theta$ and $Y=\cos^2\phi$. The common two-variable polynomial before applying $\ell_T$ in both variables is the average of
$\cos^{2d}(\theta-\phi)$ and $\cos^{2d}(\theta+\phi)$. Expanding by the addition law gives (4), while expanding in powers of $e^{2i\theta}$ gives (5). Polynomial identity on the unit square suffices. On that square $Q_k(\cos^2\theta)=\cos(2k\theta)$ is the scalar part of $(\cos(2\theta)+I\sin(2\theta))^k$ for any imaginary unit quaternion $I$. This rotation acts on the moment index. The [Frobenius scalar](../prime-lists/ShortWindows.md) acts earlier, when determining the prime weights.

## 2. The vector before truncation

Let $v_d(q)$ have coordinates
$$
 (v_d(q))_k=\sqrt{\binom{2d}k}\,
       R^{2d-k}q^k/(R^2+q^2)^d,\qquad 0\le k\le 2d.
$$
Use the Euclidean norm on complex vectors. With $u(q)=(R,q)/\sqrt{R^2+q^2}$ and the **bilinear** dot product,
$$
 v_d(q)\cdot v_d(r)=(u(q)\cdot u(r))^{2d},\qquad
 \|v_d(q)\|=\left(\frac{R^2+|q|^2}{|R^2+q^2|}\right)^d .
\tag{6}
$$
Both formulas are the finite binomial theorem. For $q=y-ib$ with $|b|<R$,
$$
 \|v_d(q)\|\le
 \left(\frac{R^2+b^2}{R^2-b^2}\right)^d.
\tag{7}
$$
In fact the square of the ratio inside (6) is $(1-4R^2 b^2/(R^2+|q|^2)^2)^{-1}$.

Write $q_\rho=-i(\rho-1/2)=\gamma-i\delta$. When the prime sum in (3) is completed, the squared-coordinate product gives
$$
 a_l^\infty=\frac12\sum_\rho\frac{1}{R^2+q_\rho^2}
                    \left(\frac{R^2}{R^2+q_\rho^2}\right)^l.
\tag{8}
$$
For clarity, multiply the completed function by $s(s-1)=x-1/4$, pair the zeros at $s$ and $1-s$, and take the derivative of its logarithm in $x$. The even entire function of $s-1/2$ has order at most one, so the product in $x$ has order at most one half. Its logarithmic derivative is the sum of the simple fractions, with multiplicity, as in [Spectrum](Spectrum.md). A central zero of order $2h$ contributes $h/x$. This explains the factor $1/2$ even there. Expansion about $R^2$ proves (8).

Insert zero coordinates in the odd positions of the vector with entries $\sqrt{\binom{2d}{2j}}B_j$ at even positions. Call it $U_T$. The vector from (8) is
$$
 U_\infty(T)=\frac12\sum_\rho\frac{v_d(q_\rho)}{R^2+q_\rho^2} .
\tag{9}
$$
The odd positions cancel by reflection. The sum of the absolute scalar weights is $o(1)$ as $R\to\infty$ by domination by a constant times $1/(1+\gamma^2)$, summable by the order-one product. Uniformly for $0\le b\le1$,
$$
 d\log\frac{R^2+b^2}{R^2-b^2}=2b^2 R^2+O(R^{-2}).
\tag{10}
$$
Equations (7) and (10) give $\|U_\infty(T)\|\le o(1)\exp(\alpha_K^2 T/2)$.

## 3. Why the prime cutoff can be exactly $T$

Bounding the individual moments and then adding absolute binomial coefficients would cost an exponential in $d$. Instead I estimate the length of the vector contributed by each omitted prime power.

For $t>0$ and $0<\sigma<R$ the residue at $z=\sqrt{x}$ gives
$$
 \frac{e^{-(1/2+\sqrt{x})t}}{2\sqrt{x}}
 =\frac1{2\pi}\int_{\mathbb R}
 \frac{e^{-(1/2+\sigma+iy)t}}{x-(\sigma+iy)^2}\,dy .
\tag{11}
$$
Close the upward vertical line on the right. The clockwise orientation cancels the negative sign of the residue. Near $Z=0$ the integrand and every fixed Taylor coefficient have an integrable majorant. The $l$th coefficient of the reciprocal in (11) is
$R^{2l}/(R^2+q^2)^{l+1}$ with $q=y-i\sigma$. After (4) its vector is the even-coordinate projection of $v_d(q)/(R^2+q^2)$.

Take $\sigma=1$. The length contributed per unit of prime log weight is bounded by
$$
 \frac{e^{-3t/2}}{2\pi}\,
 \left(\frac{R^2+1}{R^2-1}\right)^d
 \int_{\mathbb R}\frac{dy}{R^2-1+y^2}
 =\frac{e^{-3t/2}}{2\sqrt{R^2-1}}
 \left(\frac{R^2+1}{R^2-1}\right)^d .
\tag{12}
$$
For a rational prime power $p^h$, its total log weight is at most $[K:\mathbb Q]\log p$ by $\sum e_i f_i=[K:\mathbb Q]$. Thus $\Psi_K(X)\ll_K X$ by Chebyshev's bound. Partial summation gives $\sum_{t>T}\log N\mathfrak q\,e^{-3t/2}\ll_K e^{-T/2}$. Since $2R^2=T/2$, (10) and (12) prove
$$
 \|U_T-U_\infty(T)\|\ll_K T^{-1/2}.
\tag{13}
$$
This bound uses no information about the zeros. It is a uniform arithmetic bound on the discarded powers. The retained part is where the open question lies.

## 4. Why cancellation cannot hide the leading rate

Suppose $\alpha_K>0$. Evaluate the vector with a fixed complex argument $r=g+ib$, $g\in\mathbb R$, $b>0$. The norm of the functional $U\mapsto U\cdot v_d(r)/\|v_d(r)\|$ is one by Cauchy–Schwarz. For fixed $q=\gamma-i\delta$ the exponential rate, on the $R^2$ scale, is
$$
 \lim_{R\to\infty}\frac1{R^2}\log
 \left|\frac{v_d(q)\cdot v_d(r)}{\|v_d(r)\|}\right|
 =(\delta+b)^2-(\gamma-g)^2-2b^2=:P_{g,b}(q).
\tag{14}
$$
Indeed the base raised to the power $d$ in the numerator is
$1-R^2(q-r)^2/((R^2+q^2)(R^2+r^2))$. Expand its logarithm at infinity. For the denominator use (6), which for each fixed $r=g+ib$ gives
$$
 \log\|v_d(r)\|
 =-\frac d2\log\left(1-\frac{4R^2b^2}{(R^2+|r|^2)^2}\right)
 =2b^2R^2-4g^2b^2+O_r(R^{-2}).
$$

This calculation can be made uniform outside a finite set. The exact absolute value on the left before taking logs equals
$$
 \|v_d(q)\|\left(1-
 \frac{R^2|q-\bar r|^2}{(R^2+|q|^2)(R^2+|r|^2)}
 \right)^d .
\tag{15}
$$
Take a fixed $M>2|r|+1$. For $|\gamma|>M$ and $R\ge M$ the fraction is at least $M^2/(16R^2)$. This follows from $|q-\bar r|\ge |q|/2$, $R^2+|r|^2\le2R^2$ and monotonicity of $u/(R^2+u)$. Thus the tail in (9), after projection, has rate at most $2\alpha_K^2-M^2/16$ by (7) and (10). It can be made arbitrarily negative.

Choose any zero with $\delta>0$ close to $\alpha_K$. At $(g,b)=(\gamma,\delta)$ its value in (14) is $2\delta^2$. Perturb $(g,b)$ by as little as desired to avoid ties. For distinct sites the equality of their two values is a proper affine line, and there are only countably many such lines. The maximum exists because (14) tends to minus infinity with $|\gamma|$. Choose $M$ so the tail rate lies strictly below that maximum. Of the remaining finitely many sites exactly one has the maximum. Its repetitions have identical phase and add with their multiplicity. Its weight in (9) has size asymptotic to that multiplicity divided by $2R^2$. Every other term is exponentially smaller, so the absolute projected sum has rate exactly the maximum. The error (13) does not affect a positive rate.

It follows that $\liminf R^{-2}\log\|U_T\|\ge2\alpha_K^2$. The reverse inequality follows from (7)–(10) and (13). Since $\mathcal E_K(T)=\|U_T\|^2$ and $T=4R^2$, this proves (1). When $\alpha_K=0$ the upper bound already gives $U_T\to0$. The evaluating argument $r$ occurs only in this proof, never in the test.

## 5. Scope and a check on the arithmetic

The finite identity (5) is a change of coordinates on one real vector. It does not make the original signed [pair decrement](PairGap.md) a sum of positive terms. Equation (13) controls all omitted prime powers, including ramified primes. Neither estimate bounds the retained vector at arbitrarily large stages.

[The interval program](s3-height/rotation_w.py) evaluates (3)–(5) in $W$. It also compares the direct Taylor series for the prime terms with their expansion from moments of $t$. These are implementation checks. Equations (1), (13) and (14) are written proofs, separate from the Lean theorem about consecutive dyadic readings.
