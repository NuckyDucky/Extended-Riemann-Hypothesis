# Gaussian tests for the two residue classes

With $t_1=1/32$ and $t_2=2/32$, the determinant of $[Z(t_i+t_j)]$ for the four completed factors is **positive** ($7.15126943$). Omitting their conductor and gamma terms gives a **negative** determinant ($-0.0000406971$). The balanced quotient also gives a **negative** determinant ($-0.08403793$). These two negative determinants show exactly where the Gram test would give a false alarm.

Below, the line assertion concerns just the four relative factors, in the ordinary variable $w=2s$ where $s$ is the Super Zeta variable. The two-grid criterion is a deduction here. The arithmetic signs for all matrix sizes remain open. [LiuCylinder.criterion](LiuCylinder.lean) requires a separate estimate for **every** finite Galois field.

## The four twists and the two signs

Let $L$ be the compositum of the splitting field of $X^3-X-1$ with $\mathbb Q(\zeta_{12})$ and $B=\mathbb Q(\sqrt{-23},\zeta_{12})$. On $S_3\times(\mathbb Z/12)^\times$ take the standard representation twisted in order by $1,\chi_{-4},\chi_{-3},\chi_{12}$. Denote the four Artin functions by $L_i$. Put

$$
A=L_1L_4,\qquad C=L_2L_3,\qquad F=AC,\qquad D=A/C,\qquad
\zeta_L/\zeta_B=F^2.
$$

The last equality comes from subtracting the abelian characters in the regular representation. Each two-dimensional constituent occurs twice. Induction of a nontrivial cubic character from $A_3$, times the indicated twist on the residue factor, realizes each $L_i$ as a nontrivial finite-order Hecke function over $\mathbb Q(\sqrt{-23})$. We use their entire order-one completions, functional equations and $O(T\log(2+T))$ zero counts. The four representations are self-dual. No line hypothesis enters the explicit formula.

The cubic discriminant is $-23$. Tame transposition inertia has a one-dimensional fixed space at 23, so the standard conductor is 23. The twisting conductors $1,4,3,12$ are coprime to 23. At a prime of twist ramification the unramified two-dimensional factor doubles the character conductor exponent. Thus the four conductors are $23,368,207,3312$, with $N_A=N_C=76176$. Complex conjugation is a transposition, so each twist has one direction of each parity. Its gamma factor is $\Gamma_{\mathbb R}(w)\Gamma_{\mathbb R}(w+1)=2(2\pi)^{-w}\Gamma(w)$.

Write $T_{p,k}$ and $d_{p,k}$ for the coefficients of $\log p\,p^{-kw}$ in $-F'/F$ and $-D'/D$. The cylinder mark in $(F^2)'/F^2$ is $c_{p,k}=-2T_{p,k}$. For $p\nmid138$, let $r=p\bmod12$ and $g$ be its cubic Frobenius. With $a=\chi_{-4}(p)^k$, $b=\chi_{-3}(p)^k$ and $t_k=\operatorname{tr}_{\rm std}(g^k)$ we obtain

$$
T_{p,k}=(1+a)(1+b)t_k=4\,\mathbf1_{r^k=1}t_k,\qquad
d_{p,k}=(1-a)(1-b)t_k=4\,\mathbf1_{r^k=11}t_k.
$$

[LiuOpposite](LiuOpposite.lean) uses $-2d_{p,1}$ for the opposite matrix, as checked in [LiuBalanced.matrix_trace](LiuBalanced.lean). With that common scale the squares agree. The $\pm1$ spaces of translation by 11 on the relative subspace select the twists of $A$ and $C$, respectively. They have dimension eight each. The $C$ part reverses sign in the opposite matrix. Directly using $d_{p,1}$ in place of $-2d_{p,1}$ would divide its Gram matrix by four.

### The missing local terms

At 2 and 3 the cubic is irreducible. Of the two nontrivial primitive characters of conductors 4 and 3, precisely one is ramified and the other takes value $-1$. At 23 the decomposition group normalizes the inertia transposition and hence equals inertia. Frobenius acts trivially on the invariant line. In the table $\epsilon=(-1)^k$ and $v_k=2$ for $3\mid k$, $-1$ otherwise.

| Prime | $T_{p,k}$ | $d_{p,k}$ |
|---|---:|---:|
| 2 or 3 | $(1+\epsilon)v_k$ | $(1-\epsilon)v_k$ |
| 23 | $2(1+\epsilon)$ | $2(1-\epsilon)$ |

Thus **every even exponent vanishes in $D$**, including at ramified primes. For good primes define $b_{p,j}=4\mathbf1_{r^j=11}(1+\operatorname{sgn}(g^j))$ and for the three bad primes set $b_{p,j}=4\mathbf1_{j\text{ odd}}$. Then $d_{p,3j}=b_{p,j}$, since $\operatorname{tr}_{\rm std}(g^{3j})=1+\operatorname{sgn}(g^j)$. For $\Re w>1$,

$$
-\frac{D'}{D}(w)-\sum_{p,j\ge1} b_{p,j}\log p\, p^{-3jw}
=\sum_{p,\ (k,6)=1}d_{p,1}\log p\,p^{-kw}.
$$

No chain-rule factor of three occurs in this coefficient substitution. The terms $k\ge5$ on the right converge absolutely for $\Re w>1/5$ by comparison with $\sum_p(\log p)p^{-5\Re w}/(1-p^{-\Re w})$. This continuation of the tail makes no claim about convergence of the first powers. [LiuBalanced](LiuBalanced.lean) proves the coefficient identities given these local models. The field and conductor arguments above are mathematical inputs.

## A corrected explicit formula

Let $Z_E(t)$ count **all** zeros of the completion of $E=A,C,F$, with multiplicity, weighted by $e^{t(\rho-1/2)^2}$. Include real zeros and both signs of the ordinate. Set $Z_D=Z_A-Z_C$. Use $f_t(x)=e^{-x^2/(4t)}/\sqrt{4\pi t}$ and

$$
J(t)=\sqrt{t/\pi}\int_{\mathbb R} e^{-ty^2}
  \Re\big(\psi(1/2+iy)-\log(2\pi)\big)\,dy,\qquad
W_{p,k}(t)=\frac{\log p}{p^{k/2}} f_t(k\log p).
$$

Integrate the completed logarithmic derivative against $e^{t(w-1/2)^2}$ on $\Re w=2$, shift to $-1$ along good heights and reflect. The two vertical integrals give twice the right-line contribution. Move the conductor and gamma terms to $\Re w=1/2$ and use Gaussian inversion on the Euler series. The horizontal edges vanish by Gaussian decay and the Hecke logarithmic derivative bounds. This gives

$$
\begin{aligned}
Z_F(t)&=f_t(0)\big(2\log 76176+8J(t)\big)+\sum_{p,k}c_{p,k}W_{p,k}(t),\\
Z_D(t)&=-2\sum_{p,k}d_{p,k}W_{p,k}(t),\\
Z_F+Z_D&=2Z_A,\qquad Z_F-Z_D=2Z_C.
\end{aligned}
$$

The weighted sum over zeros of the completed relative quotient equals $2Z_F$. The conductor-balanced difference cancels the entire common completion term and has signed multiplicities. Under the relative line assertion the matrices $M_E=[Z_E(t_i+t_j)]$ therefore satisfy $-M_F\preceq M_D\preceq M_F$. The same bounds hold for their first differences. They retain the signed information while testing two positive sums.

## Two time grids suffice for an exact criterion

Write $\lambda_\rho=-(\rho-1/2)^2$ and $Z=Z_F$. The following statements are equivalent under the analytic properties above.

1. Every relative zero satisfies $\Re\rho=1/2$.
2. $Z$ is completely monotone on $(0,\infty)$.
3. For $h\in\{1/32,\sqrt2/32\}$ and **every** $n\ge1$, both real symmetric matrices below are positive semidefinite, with $0\le i,j<n$.

$$
H_{ij}=Z((i+j+2)h),\qquad
H^\Delta_{ij}=Z((i+j+2)h)-Z((i+j+3)h).
$$

**Proof.** On the line the exponents are $\gamma^2\ge0$. The zero count gives locally uniform convergence of all differentiated sums. This proves 1 implies 2. Bernstein's theorem writes a completely monotone $Z$ as a Laplace transform of a positive measure on $[0,\infty)$. Testing a real polynomial $P$ against either matrix integrates $q^2P(q)^2$ or $q^2(1-q)P(q)^2$ for $q=e^{-hx}$. This proves 2 implies 3.

For the converse fix a grid and group the zeros by $q=e^{-h\lambda_\rho}$ with total multiplicity $m_q>0$. There are finitely many $q$ outside each disk about zero and $\sum m_q|q|^2<\infty$, since $\Re\lambda_\rho\ge(\Im\rho)^2-1/4$. The matrix tests now sum $m_q q^2P(q)^2$ and $m_q q^2(1-q)P(q)^2$ over these possibly complex points.

Suppose $q_0$ is nonreal. Let $R=|q_0|$. On the finite set $|q|\ge R$ choose a polynomial $P_m(x)=(x/R)^m L_m(x)$ taking values $i/q_0$ at $q_0$, its conjugate at $\bar q_0$, and zero elsewhere. Interpolate $L_m$ on this fixed set. Its prescribed values are uniformly bounded and conjugate-symmetric, so its coefficients are bounded independently of $m$ and real. On $|q|<R$, $P_m(q)$ is uniformly bounded and tends to zero pointwise. Dominated convergence leaves $-2m_{q_0}$ in the first quadratic form, a contradiction.

Both spacings therefore give real $q$ for each zero. Then $h\Im\lambda_\rho\in\pi\mathbb Z$ for both, forcing $\Im\lambda_\rho=0$ by the irrational ratio. A real $q_0>1$ is excluded by the same interpolation with value $1/q_0$ at that single point. The second quadratic form tends to $m_{q_0}(1-q_0)<0$. Hence $\lambda_\rho\ge0$, which forces the line. This proves 3 implies 1.

Real off-line zeros are precisely why the second test matters. A growing real exponential gives positive semidefinite ordinary Gram matrices. Collisions at a sampled value of $q$ are harmless here because multiplicities add. This argument would fail for $D$.

The proposed Laplace-transform proof of 2 implies 1 works as well. For $t_0>0$ the transform of $Z(t+t_0)$ initially converges for $\Re z>1/4$. Its partial fractions $\sum_\rho m_\rho e^{-t_0\lambda_\rho}/(z+\lambda_\rho)$ converge normally off their poles. Bernstein's measure tilted by $e^{-t_0 x}$ has finite mass $Z(t_0)$, so its Stieltjes transform is holomorphic off $(-\infty,0]$. Each grouped pole has nonzero residue, which forces $-\lambda_\rho\in(-\infty,0]$.

### What is required on the second grid?

The proof uses the first differences only after the two ordinary grids force every exponent to be real. At that point testing $H^\Delta$ at $h=1/32$ alone excludes every $q>1$. Thus **three** families of positive semidefinite matrices suffice. The second first-difference family is an extra numerical check. It also suffices to test an unbounded sequence of sizes in each family, since each smaller matrix is a leading principal submatrix. A test of finitely many sizes has a different scope.

[LiuMoments.lean](LiuMoments.lean) checks three parts of this argument for arbitrary matrix sizes or individual atoms.

* Given convergent samples $z_k=\sum_r m_r e^{-kh\gamma_r^2}$ for $k\ge2$, with $h\ge0$ and $m_r\ge0$, `gaussian` proves positivity of the ordinary and first-difference matrices. The proof takes the entrywise limit of sums of positive outer products, with the factor $1-e^{-h\gamma_r^2}$ on differences. The index set need not be finite.
* `paired` proves $-(A+C)\preceq A-C\preceq A+C$ if and only if $A$ and $C$ are positive semidefinite. It applies separately to the ordinary and first-difference matrices.
* `two_grids` and `on_line` prove that if the individual values $e^{h(\rho-1/2)^2}$ are real on both stated grids and the first is at most one, then $\Re\rho=1/2$. They use the irrationality of $\sqrt2$.

The explicit formula, zero-count input and interpolation of individual atoms from positivity at all sizes are written arguments here. They remain outside this Lean module.

## Reproducible finite checks

Run `python check_gaussian.py` in this directory with `python-flint==0.9.0`. [The checker](check_gaussian.py) uses 128-bit Arb arithmetic. It counts roots modulo every prime through 4096 and computes the two products separately. It verifies all twelve proposed root counts. [The recorded intervals](GaussianIntervals.txt) include both grids and all the tested orders. The entries below are rounded from sign-definite intervals for the leading $2\times2$ determinants. The raw column includes the three ramified primes and omits only the completion term.

| $h$ | $Z_F$ | $Z_D$ | Raw $\sum c_{p,k} W_{p,k}$ |
|---|---:|---:|---:|
| $1/32$ | $7.15126943$ | $-0.08403793$ | $-0.0000406971$ |
| $\sqrt2/32$ | $3.91564580$ | $-0.12276122$ | $-0.000469205$ |

For each of $A,C,F$ on both grids, **all 60 leading minors** across $H,H^\Delta$ of sizes one through five have positive lower endpoints. The smallest enclosure is $1.4947224\cdot10^{-13}\pm3.87\cdot10^{-21}$. Sylvester's criterion gives positive definiteness of these finite matrices. This is interval computation with explicit tails, separate from the Lean identities.

For the prime tail put $L_0=\log4096$, $a=L_0/(2t)-1/2>0$. Each pair's omitted sum is bounded by

$$
8 f_t(0)e^{L_0/2-L_0^2/(4t)}(L_0/a+1/a^2).
$$

Indeed the trace has magnitude at most four. Majorize prime powers by all integers with the decreasing weight $(\log x)x^{-1/2}e^{-(\log x)^2/(4t)}$, integrate from 4096, and use the tangent of $u/2-u^2/(4t)$ at $L_0$.

The checker intersects two enclosures for $J$. The digamma series gives $|\Re\psi(1/2+iy)-\log(2\pi)|\le4+10y^2$ by summing $(j+1/2)^{-3}$. Integrating this majorant beyond $|y|=40$ bounds the first tail. Gaussian averaging of the integral formula for the digamma difference gives the second expression

$$
J(t)=-\gamma_E-\log(8\pi)+
\int_0^\infty\frac{1-e^{-x^2/(4t)}}{2\sinh(x/2)}\,dx.
$$

The omitted intervals below $\epsilon=2^{-52}$ and above $128$ cost at most $\epsilon^2/(8t)+2e^{-64}/(1-e^{-128})$. These follow from $1-e^{-v}\le v$, $2\sinh(x/2)\ge x$ and the geometric denominator at infinity.

## What transfers from Liu and what the phase average measures

[Applications II](Applications-II.md) and the [page concordance](Pages.csv) locate the following steps in Baiying Liu, *Two alternative proofs of Artin holomorphy and the extended Riemann hypothesis, with applications*, Hexagon 2612.02665v2. Pages 100–172 develop particular field and finite zero tests. Pages 173–180 turn to relative orders and descent. On p. 130, (49) compares $M,M'$ for the $A_5$ example after excluding real zeros, and sums over positive ordinates. That convention cancels a factor of two. Here we retained both ordinates and real zeros.

**Signed blocks.** Theorem 38.1, pp. 181–184, requires the boundary phase and real-axis hypotheses plus control of the individual negative logarithmic coefficients. Its sparse option (65)–(66) requires polynomial growth of $b_j^-$ and $L/J\to\infty$. For $\log F^2$, the good first coefficients are $16,0,-8$ in residue 1. The negative class has density $1/12$ by Chebotarev, so its unit log block alone has mass $\asymp e^{j/2}/j$. The signed $D$ also has negative first terms of density $1/12$ in residue 11. Neither satisfies the needed bound. The phase of the unbalanced positive-degree $F^2$ also retains a gamma term of order $y\log y$ in its argument. Theorem 38.3, pp. 186–190, assumes its own weak match, descent and line hypothesis for an auxiliary field of degree $d$, with $R\ge12d$. The inner interval in (76) has the same shape as our windows, but $R=5/4$ is outside that result.

**Shell smoothing.** In [LiuFrequency](LiuFrequency.lean) the positive part is taken after summing a shell. For $K\ge0$ of integral one supported in $[-b,b]$, convexity and Fubini give $\int_{U+b}^{V-b}(K*g)_+\le\int_U^V g_+$. This preserves the upper bound on a slightly smaller window. The converse for one fixed smoothing has no such justification. Liu's p. 188 kernel is compactly supported in **frequency**. His truncation uses $\lambda\le J+4$ and $X=RJ-4$ in the multiplier, with the discarded range controlled separately.

**Prime rotations.** The integral paint in [CylinderWeilTrace](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/blob/3e1800be925e99decb6138bd1efc919ddfeb9f48/verification/cylinder-painting-research/CylinderWeilTrace.lean) is three times the unscaled paint. With $N=i+j-k$, $n=N/\sqrt3$ and $\omega=e^{2\pi n/3}$, the unscaled values satisfy $(-2,1+N,1-N)=-2(1,\omega^2,\omega)$, and swaps give zero. The turn orientation requires a labeling or a place. For a fixed finite prime set, unique factorization gives product Haar measure in the long continuous $y$ average of $p^{-ny}$. For $S=\sum a_p p^{-ny}$ with all coefficients in that slice, pairing equal prime products gives

$$
E_2=\sum |a_p|^2,\qquad E_4=2 E_2^2-\sum|a_p|^4.
$$

For $E_2>0$ Paley–Zygmund gives probability at least $1/8$ for $|S|^2\ge E_2/2$. The twelve unit-weight marks give $(E_2,E_4)=(28,1456)$. With powers included the general formula is $E_4=\sum_m|\sum_{ab=m}u_a u_b|^2$, where $u_j$ are the coefficients indexed by integers. Four unit coefficients at $2,4,8,16$ give $(4,44)$ and violate $E_4\le2E_2^2$. Liu instead groups by prime and bounds the fourth moment of a **real phase increment** by $3v_0^2+o(1)$, using a vanishing largest summand and frequency spacing on p. 189. His extra phase coordinate can resonate with finitely many primes.

The auxiliary average controls neither $y=0$ nor the unrotated cofinal area. [LiuFrequency.sharp](LiuFrequency.lean) attains that area with the observed shell sign. [LiuReturn.restore](LiuReturn.lean) shows which extra abelian and total masses recover the one-weight discrepancy. A uniform arithmetic estimate for the required windows, or positivity at every matrix size for the fixed relative problem, still needs proof.
