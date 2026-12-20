# Two prefixes determine a fitted row

How much of a signed prime window do we have to keep? There are two distinct questions.

* **For one finite row**, two prefixes determine the smallest possible maximum error. Each prefix may use a different coordinate. The pair can change with the row.
* **For the growth exponent in the split example**, the real coordinate alone suffices. The other coordinates buy precision when integrating the smooth weight in [the direct argument](CylinderCell.md).

The local identities and the finite minimax theorem have Lean proofs. The transfer and growth estimates below are written arguments. **An independent subpower bound on the signed prime prefixes remains open.** No critical-line bound is used to derive the conditional transfer.

## The measurement

Use $0<\beta\le1/10$, $r=e^{-\beta}$ and $0\le a(p)\le1$. Define

$$
T_r(z)=\max(0,\min(z-r,1-rz)),\qquad
U(Y)=\sum_p a(p)\log p\,T_r(Y/p).
$$

For fixed $s>0$ put $x_m=m^s$, $t_m=\log x_m$, $I_m=[t_m,t_{m+1}]$ and $\delta_m=t_{m+1}-t_m$. For $u\in I_m$ set $Y=e^u$, $v=x_m/Y$ and $g_b(u)=(U(Y)-bY)/\sqrt{x_m}$. Store the signed integrals

$$
Q_{m,k}(b)=\int_{I_m}v^k g_b(u)\,du,\qquad k=0,2,3,4,
$$

in the real, $i,j,k$ positions of a quaternion, respectively. The power index is separate from the name of the quaternion unit. Do not divide by the cell length. Write $Q_{m,k}(b)=Q_{m,k}(0)-b\mu_{m,k}$. All masses are positive and

$$
0<\mu_{m,k}\le\mu_{m,0}=(x_{m+1}-x_m)/\sqrt{x_m}\asymp_s m^{s/2-1}.
$$

Take the first $l\in\{1,2,3,4\}$ coordinates in this order. On the integers $M\le m<R$ index each nonempty prefix and retained coordinate by $i=(n,k)$, where $M<n\le R$. Its mass and uncentered reading are

$$
X_i=\sum_{M\le m<n}\mu_{m,k},\qquad Y_i=\sum_{M\le m<n}Q_{m,k}(0).
$$

We measure $D_l(M,R)=\min_b\max_i|Y_i-bX_i|$. This uses the coordinate maximum norm. Replacing it by Euclidean norm changes the optimum by a factor between one and two. The exact pair formula below uses the maximum norm.

## The exact area and the best slope

For **any** nonempty finite family with $X_i>0$,

$$
\boxed{\quad D=\max_{i,j}\frac{|X_iY_j-Y_iX_j|}{X_i+X_j}.\quad}
$$

For a maximizing pair the unique optimum is $b_*=(Y_i+Y_j)/(X_i+X_j)$. This also covers a single point and zero error. Indeed, a budget $B\ge0$ permits the closed intervals

$$
(Y_i-B)/X_i\le b\le (Y_i+B)/X_i.
$$

The largest lower endpoint is at most the smallest upper endpoint precisely when all pair bounds hold. At the maximum, the two corresponding intervals touch. Equivalently, the two residuals are equal and opposite. This proves both formulas. The extremal pair must still be found or certified among all prefixes.

In quaternion coordinates, pack the two scalars as $P_i=X_i+\mathbf iY_i$. The $\mathbf i$ coordinate of $P_j\overline{P_i}$ is the signed determinant. Replacing every $Y_i$ by $Y_i-bX_i$ leaves that coordinate unchanged. Thus a single pair can certify a failure **simultaneously for every slope**. This is planar area in a quaternion subalgebra. It uses neither a fourth-degree ordered product nor a least-squares objective. See [area, shear, feasibility, sharpness and slope](PrefixFit.lean).

There is also a linear-time test within a factor of two. For the full real prefix $e=(R,0)$ take $b_e=Y_e/X_e$. Since $X_i\le X_e$,

$$
D\le\max_i|Y_i-b_eX_i|\le 2D.
$$

Subtract the optimal affine term and use the triangle inequality. In particular the test can use the observed data alone, without knowing a density. See [recentering and signed runs](MomentPrefix.lean).

## Example with all contributing primes

Take $r=15/16$, $s=3$ and the primes $p>23$ for which $x^3-x-1$ splits completely. A pair is displayed as (number of cells, power index). The two rows use $R=4M$.

| Start | Coordinates | Pair | Best error | Full real endpoint error |
|---:|:---|:---|---:|---:|
| 4 | real | (12,0) and (5,0) | 0.00243660870 | 0.00329842092 |
| 4 | real and $i$, with or without the later coordinates | (12,0) and (5,2) | 0.00253007556 | 0.00329842092 |
| 8 | each of the four choices | (22,0) and (14,0) | 0.00163593615 | 0.00236302177 |

The $i$ coordinate changes the first optimum. Two real prefixes suffice for the second. [Reproduce the calculation](check_moment_rows.py) with Python 3.10 or newer. The program integrates affine pieces and compares the formula to the interval endpoints at 68-digit working precision. For a separate comparison with the smooth weight it restricts to complete prime tents, tries both zero and nonzero centering and splits the cell containing the query. These are finite numerical checks.

## Direct transfer with one to four coordinates

Assume the ordinary density $\sum_{p\le x}a(p)\log p=\lambda x+o(x)$. Put $c=\lambda\beta(1-r)$ and use $F,Z,\kappa,\Phi$ from [the integral calculation](CylinderCell.md). For clarity,

$$
F(y)=\begin{cases}3y-4y^2/3+y^3/4,&0<y\le1,\\
4-(\log y+25/12)/y,&y\ge1,\end{cases}
\qquad Z(X)=\sum_p\frac{a(p)\log p}{p}F(X/p).
$$

**Conditional theorem.** Suppose for fixed $C,N\ge0$, for every sufficiently large integer $j$, with $M=2^j$,

$$
D_l(M,4M)\le C(1+j)^N .
$$

If $0<s\le 2l+4$, then uniformly over $X,q\ge1$,

$$
\left|Z(qX)-Z(X)-4\lambda\log q\right|
\ll (1+\log X)^N/\sqrt X .
$$

| Retained powers | Range proved here | Additional error for $s\ge2$, before the exponential weight |
|:---|:---|:---|
| 0 | $s\le6$ | $O(M^{s/2-3})$ |
| 0, 2 | $s\le8$ | $O(M^{s/2-4})$ |
| 0, 2, 3 | $s\le10$ | $O(M^{s/2-5})$ |
| 0, 2, 3, 4 | $s\le12$ | $O(M^{s/2-6})$ from the crossing cell alone |

The table records sufficient ranges for this proof. It makes no assertion of optimality. The power of the logarithm stays the same. A single class supplies only its own estimate.

### Recovering the center on the overlaps

Write $B_j=(1+j)^N$. At any fit of size $O(B_j)$, every consecutive subsum in the row is bounded by twice this amount. On the shared real indices $[2M,4M)$ the mass is comparable to $M^{s/2}$. Subtraction gives

$$
|b_j-b_{j+1}|\ll_s B_j M^{-s/2}.
$$

The prime number theorem assumed above gives $U(Y)/Y\to c$ by rescaling the two pieces on $[r,1/r]$. The full real slope averages this ratio with positive weights and differs from $b_j$ by $O(B_j M^{-s/2})$. Hence $b_j\to c$. Sum the preceding inequality over the doubling sequence. The geometric factor dominates the polynomial in $j$, giving $|b_j-c|\ll B_j M^{-s/2}$. Every prefix mass is $O_s(M^{s/2})$. All retained prefixes and consecutive subsums at $c$ therefore obey the same order of bound. The [finite overlap inequality](MomentPrefix.lean) isolates the only division by a mass.

### Recovering the size inside one cell

We need an estimate between sample points. Work on two consecutive cells $I_m,I_{m+1}$ with $M\le m<2M$ and set $x=x_m,\delta=\delta_m\asymp_s 1/M$. Use $\sqrt x$ as the denominator on both cells. The variable $Y$ ranges over an interval of length $O_s(x\delta)$.

Extend the affine piece of each tent at the left endpoint throughout this interval. Only primes with a bend $rp,p,p/r$ in it cause error. Such primes lie in the union of three intervals of length $O_s(x\delta)$, at heights comparable to $x$. On these intervals the difference in slopes of the tent is $O(1/x)$. Thus, for some affine function $L$ of $Y$,

$$
\left|(U(Y)-cY)/\sqrt x-L(Y)\right|\le E,\qquad
E\ll_s\frac{\delta}{\sqrt x}\sum_{\text{bends}}\log p.
$$

For $s\ge2$ the elementary upper sieve below gives $E\ll_s \sqrt x\,\delta^2$. For $0<s<2$ counting integers gives $E\ll_s \delta(x\delta+1)\log(2x)/\sqrt x=O_s(1)$.

The two logarithmic means of the normalized reading are $Q_{m,0}(c)/\delta_m$ and $\sqrt{x_{m+1}/x_m}\,Q_{m+1,0}(c)/\delta_{m+1}$. Each has size $O_s(B_j/\delta)$. This includes $m=2M-1$ because the row contains $2M$. The two means of $L$ are its values at the two means of $Y=e^u$. These arguments are separated by at least $x(\delta_m+\delta_{m+1})/2$, by integrating $(e^u)'\ge x$ between points of the adjacent intervals. Linear interpolation and extrapolation over a distance $O_s(x\delta)$ now give

$$
\sup_{I_m}|g_c|\ll_s B_j/\delta + E. \tag{1}
$$

This argument uses the next real coordinate only, even when the other coordinates are retained.

### A short elementary sieve estimate

For $s\ge2$ put $H=x/m\ge\sqrt x$. Cover the three bend intervals by intervals of length $O_s(H)$. Consider one such interval of length $L$, located at height comparable to $x$. Let $R_0=\lfloor H^{1/8}\rfloor$ and set

$$
G=\sum_{r'\le R_0}\frac{\mu(r')^2}{\varphi(r')},\quad
y_d=\frac{\mu(d)}{\varphi(d)G},\quad
\lambda_d=d\sum_{k\le R_0/d}\mu(k)y_{kd}\quad(d\le R_0).
$$

Here $\mu$ is the Möbius function. Since every integer has a unique expression as a square times a squarefree integer, $\sum_{n\le R_0}1/n\le \zeta(2)\sum_{n\le R_0}\mu(n)^2/n$. Hence $G\gg\log H$. We have $\lambda_1=1$, $|\lambda_d|\le R_0$ and $\sum_{d\le R_0,\ r'\mid d}\lambda_d/d=y_{r'}$ by inversion. For large $M$ all primes in the interval exceed $R_0$. Each contributes one to the nonnegative sum

$$
\sum_{n\text{ in interval}}\left(\sum_{d\mid n,\ d\le R_0}\lambda_d\right)^2
=L\sum_{d,e\le R_0}\frac{\lambda_d\lambda_e}{[d,e]}+O(R_0^4)
=L\sum_{r'\le R_0}\varphi(r')y_{r'}^2+O(R_0^4)
=L/G+O(R_0^4).
$$

The middle equality expands $\gcd(d,e)=\sum_{r'\mid d,e}\varphi(r')$. Since $\log x\le2\log H$, the total logarithmic weight is $O_s(H)$, including the endpoint case $s=2$. No equidistribution in short intervals is required.

### The four projections of the smooth weight

Let $t=\log X$, $d=X/x_m$, $z=dv=X/Y$, $f(u)=e^{-u/2}(U(e^u)-ce^u)$. The integrand for $(\Phi*f)(t)$ is

$$
d^{-1/2}W(dv)g_c(u),\qquad W(z)=z^2\kappa(z)=
\begin{cases}6z^2-8z^3+3z^4,&0<z\le1,\\1,&z\ge1.\end{cases}
$$

For a whole cell to the left of $t$ integrate the real coordinate times $d^{-1/2}$. On a whole cell to its right, all four coordinates give the exact integral

$$
d^{-1/2}(6d^2 Q_{m,2}-8d^3 Q_{m,3}+3d^4Q_{m,4})(c).
$$

At a strict interior crossing, use the real expression throughout that cell. The error is at most $4\delta^4\sup|g_c|$, since $d\ge1$ and for $z\le1$ one has $1-W(z)=(1-z)^3(1+3z)$ with $0\le1-z\le\delta$. At a common endpoint there is no crossing cost. See [projections and the cubic defect](TentQuaternion.lean).

For a whole cell to the right put $0\le1-v\le\delta$. The missing powers can be replaced as follows.

| Number kept | Substitutions | Exact remainder, original minus replacement |
|---:|:---|:---|
| 1 | $v^k\mapsto1$ for $k=2,3,4$ | $-(1-v)\sum_{a=0}^{k-1}v^a$ |
| 2 | $v^3\mapsto(3v^2-1)/2$ | $(1-v)^2(v+1/2)$ |
| 2 | $v^4\mapsto2v^2-1$ | $(1-v)^2(1+v)^2$ |
| 3 | $v^4\mapsto(1-6v^2+8v^3)/3$ | $-(1-v)^3(v+1/3)$ |

All the replacements use fixed linear combinations of the stored integrals. For $l\le3$ the pointwise error in $W(dv)$ is at most $68d^2\delta^l$, since $d\le1$. See [the polynomial estimates](MomentProjection.lean).

### Summing on disjoint halves

Sum over $M\le m<2M$. Every term retained on either side of the cutoff is a fixed linear combination of a signed coordinate times one of the monotone weights $d^{-1/2},d^{3/2},d^{5/2},d^{7/2}$. Each is $O_s(e^{-|t-t_M|/2})$ on the side where it occurs, since $t_{2M}-t_M=s\log 2$. The prefix bound and [finite summation by parts](MomentPrefix.lean) give a total $O_s(e^{-|t-t_M|/2} B_j)$. Indeed the endpoint weight plus its total variation is at most twice its maximum. A possible crossing uses just one extra real reading.

For $l\le3$ the sum of absolute approximation errors on the right, after removing the exponential factor, is at most

$$
O_s\!\left(M\delta^{l+1}\left(B_j/\delta+E\right)\right)
=O_s\!\left(M^{1-l}B_j+M^{-l}E\right).
$$

Here and in this count $\delta\asymp_s M^{-1}$ and $E$ can be taken uniformly over the half-row. The single crossing costs $O_s(\delta^3B_j+\delta^4 E)$ by (1). For $l=4$ this is the only approximation error. Thus the total obeys the stated table for $s\ge2$. For $s<2$ it is $O_s(B_j)$ as the integer bound on $E$ suffices. In every asserted range the result is

$$
\left|\int_{t_M}^{t_{2M}}\Phi(t-u)f(u)\,du\right|
\ll_s e^{-|t-t_M|/2}(1+j)^N .
$$

Sum the geometric tails over $t_M=js\log2$ and use boundedness of $f$ on the omitted left half-line. This gives $|(\Phi*f)(t)|\ll (1+t_+)^N$. The two explicit recursions in [the fixed-width proof](CylinderCell.md#all-dilations-from-the-same-width) give the asserted uniform estimate for every dilation. They require only the ordinary density to dispose of a terminal term for each fixed dilation.

## Which coordinate detects growth?

Return to completely split primes above a fixed cutoff $K\ge23$ for $W$, the splitting field of $x^3-x-1$. Here $c=\beta(1-r)/6$. Write

$$
\alpha=\sup_{\zeta_W(\rho)=0,\ 0<\Re\rho<1}(\Re\rho-1/2),\qquad
R_M=\left\lfloor M(\log M)^{4/s}\right\rfloor.
$$

**Written consequence of the two-sign estimate.** For every fixed $s>0$ and every $1\le l\le4$,

$$
\lim_{M\to\infty}\frac{\log(1+D_l(M,R_M))}{\log M}
=\limsup_{j\to\infty}\frac{\log(1+D_l(2^j,4\cdot2^j))}{j\log2}
=s\alpha .
$$

The same statements hold with the full real endpoint slope in place of the minimizer. There is no power ceiling here. This argument uses the zero expansion and the two signs in [the long-block proof](CylinderPair.md#from-both-signs-to-every-progression). The preceding direct transfer used neither.

**Proof.** The cited calculation gives $f(u)=O(1+e^{\alpha u})$ for $u\ge0$. On a cell, $g_c(u)=e^{(u-t_m)/2} f(u)$. Integrate the absolute value at $b=c$ over the entire row. On the long row this costs at most $O_s((1+\log\log M)(1+M^{s\alpha}(\log M)^{4\alpha}))$, and on the short row $O_s(1+M^{s\alpha})$. This proves both upper bounds and handles $\alpha=0$.

Suppose $\alpha>0$. For arbitrarily small fixed $0<\eta<\min(s\alpha/2,1/6)$ the same proof with scale one and power $s$ gives, for **each** sign, a log interval of radius $M^{-6\eta}$ on which

$$
\pm f(u)\ge \tfrac12 M^{s\alpha-\eta}.
$$

Both intervals lie inside the long row for every sufficiently large $M$. The proof places their centers between the logarithms of $(2M)^s$ and $(M(\log M)^{4/s}/2)^s$. Discard at most two partial cells from each interval. The mesh is $O_s(1/M)$, leaving consecutive whole cells with total log length at least $M^{-6\eta}$. Their real sums at $c$ are respectively at least $L$ and at most $-L$ for $L=\tfrac12 M^{s\alpha-7\eta}$, because the multiplying factor $e^{(u-t_m)/2}$ is at least one.

For any $b\le c$ the positive run only increases. For $b\ge c$ the negative run only decreases. Each run is the difference of two prefixes, allowing the empty prefix of value zero. Thus $2D_1(M,R_M)\ge L$. This is the [two-run argument](MomentPrefix.lean). Use $D_l\ge D_1$ and let $\eta$ tend to zero.

For the short-row lower bound, suppose its limsup were smaller and choose $p$ strictly between it and $s\alpha$. The dyadic budgets are eventually $O(M^p)$. As $p<s\alpha\le s/2$, the preceding overlap proof now sums a geometric series of ratio $2^{p-s/2}<1$. It gives the same $O(M^p)$ prefix bound at $c$. Starting with dyadic $M$, concatenate disjoint halves and a last partial half up to $R_M$. Their total cost is $O_s((1+\log\log M)R_M^p)=M^{p+o(1)}$ as an upper estimate. This contradicts the long-row limit. The factor-two endpoint estimate finishes the proof.

For this splitting field the connection to Liu's $C(T)$ uses the holomorphy and the equivalence specified in [the split test](CylinderPair.md#the-test). In particular **arbitrarily late** subpower success suffices on the long rows, while the short-row limsup formulation requires subpower bounds on **every sufficiently late** dyadic row. A uniform bound on every late short row would follow from the line condition by the same upper estimate. The open direction is to supply a bound arithmetically, without assuming the conclusion. The two-prefix formula removes the slope search. It does not bound the maximizing area.
