# One finite sum for every symmetric power of Δ

[General energy argument](Energy.md) · [Lean proof of the kernel](../Tower.lean) · [Arithmetic check](../checks/delta/TowerTest.json) · [Upper estimate](DottieBound.md)

## The test

I combine all the symmetric powers without allowing cancellation between them. Use the same Δ trace at each prime throughout. At an integer $N\ge2$ define

$$
 w_N(y)=\frac{1}{(N-1)!}\sum_{r=0}^N(-1)^r {N\choose r}
             (y-N/2-r)_+^{N-1},
 \quad t_p=\frac{\tau(p)}{p^{11/2}},\qquad b_p=\sqrt p\log p\,w_N(\log p).
$$

This is the probability density of a sum of N independent uniforms on $[1/2,3/2]$. Only primes between $e^{N/2}$ and $e^{3N/2}$ contribute. Sum over ordered pairs including the diagonal, with the prime 23 treated in the ordinary level-one way.

$$
 \boxed{\displaystyle
 T_N=\sum_{p,q}\frac{b_pb_q}{\max(p,q)^2}
       \left(\frac{12}{9-10t_pt_q+4(t_p^2+t_q^2)}-1\right).}             \tag{1}
$$

All inputs are finite. No zero ordinates or symmetric-power tables enter the definition.

**Claim.** The following are equivalent.

1. All the nontrivial zeros of $L(s,\mathop{\mathrm{Sym}}\nolimits^j\Delta)$ lie on $\Re s=1/2$ in unitary normalization, for **every integer $j\ge1$**.
2. There are arbitrarily large integers N for which $T_N\le1$.
3. $T_N\to0$.

In fact $T_N\ge0$. Put $H(z)=e^z\sinh(z/2)/(z/2)$ with $H(0)=1$, and let $B$ be the supremum of $|\Re\rho-1/2|$ over the zeros of all the indicated functions together. Then

$$
 \lim_{N\to\infty}\frac{\log(1+\sqrt{T_N})}{N}=\log H(B).               \tag{2}
$$

If any one function fails, the sum eventually exceeds **every** fixed threshold. Under simultaneous RH, $\sqrt N T_N$ has a strictly positive finite limit, computed below.

This criterion concerns one infinite family. The assertion in item 2 remains to be proved. The ordinary Riemann zeta function can be included by a separate correction given below. The test makes no claim that every automorphic L-function occurs in this family.

## Why summing over primes twice helps

Define the characters $\chi_0(t)=1,\ \chi_1(t)=t,\ \chi_{j+1}(t)=t\chi_j(t)-\chi_{j-1}(t)$. For $t=z+\bar z,\ |z|=1$ these are $\sum_{k=0}^j z^{j-2k}$. Thus $|\chi_j(t)|\le j+1$ on $[-2,2]$.

The elementary identity that makes (1) work is

$$
 K(t,u)=\frac{12}{9-10tu+4(t^2+u^2)}-1
       =\sum_{j=1}^{\infty}2^{-j}\chi_j(t)\chi_j(u).                    \tag{3}
$$

The denominator $D=1+(4-t^2)+(4-u^2)+5(t-u)^2$ is at least one. For a direct proof let $a=\chi_j(t), b=\chi_{j-1}(t), c=\chi_j(u), d=\chi_{j-1}(u)$, with $\chi_{-1}=0$, and put

$$
 F(a,b,c,d)=12ac+(4u-8t)ad+(4t-8u)bc+6bd.
$$

Expansion gives $F(a,b,c,d)=Dac+\tfrac12 F(ta-b,a,uc-d,c)$. Start with $(1,0,1,0)$, iterate and use the character bound to discard the final term. Subtract degree zero. This proof includes the endpoints. [Tower.lean](../Tower.lean) proves the bound by a conserved quadratic form, the recurrence, the infinite identity, its application to finite quadratic forms and preservation of nonnegativity.

Now put

$$
 E_{N,j}=\sum_{k\ge1}(k^{-2}-(k+1)^{-2})
         \left|\sum_{p\le k} b_p\chi_j(t_p)\right|^2 .
$$

This is the prefix identity of [Energy.lean](../Energy.lean), including the terminal weight after the last prime. Apply (3) to the finitely many pairs in (1). Absolute convergence holds by the character bound. We obtain

$$
                 T_N=\sum_{j\ge1}2^{-j}E_{N,j}\ge 2^{-r} E_{N,r}
                 \qquad (r=1,2,\ldots).                                \tag{4}
$$

The order of operations is crucial. Combine signed prime contributions inside each degree, square, then combine degrees with positive weights. Taking one linear combination of the characters before squaring would introduce cross terms.

## Uniform analytic estimates

Use the completed functions in [Newton and Thorne, Theorem A](https://arxiv.org/pdf/1912.11261#page=2) and [Thorner, §§3 and 6](https://arxiv.org/pdf/2002.10450#page=16). For $j\ge1$ the symmetric power of Δ is cuspidal of degree $j+1$, conductor one, with unitary local parameters of modulus one. Its real gamma shifts after splitting complex factors are nonnegative and bounded by $C(j+1)$. More explicitly the complex shifts are $11(\ell-1/2)$, $1\le\ell\le(j+1)/2$, for odd j, and $11\ell$, $1\le\ell\le j/2$, for even j with an additional real shift 0 or 1. Splitting a complex shift gives two real shifts one unit apart. Absolute convergence on the right and reflection put the zeros in the closed strip. A finite zero list would give a bounded completed logarithmic derivative on the positive real ray by the order-one product, contradicting the gamma growth.

### Full powers

Let $d=j+1$, $L_j(s)=L(s,\mathrm{Sym}^j\Delta)$, $B_j=\sup_\rho|\Re\rho-1/2|$ for this function. At $p^m$ the logarithmic derivative coefficient of $-L'_j/L_j$ is $\chi_j(z_p^m+z_p^{-m})\log p$ with $z_p+z_p^{-1}=t_p$. Its modulus is bounded by $d\log p$. Denote the transform from [equations (4) and (5) of the general argument](Energy.md) for all powers by $D_{N,j}(t)$, with squared norm taken against $dt/(\pi(1+t^2))$.

For clarity, the estimates used there can be made uniform here. On $\Re s=2$ the logarithmic derivative of the finite part is $O(d)$ by absolute convergence. The sum of gamma logarithmic derivatives at $2+iT$ is $O(d\log(3+d+|T|))$ since all the shifted arguments are bounded away from zero. The positive real-part formula on that line gives

$$
 \#\{\rho:|\Im\rho-T|\le1\}\ll d\log(3+d+|T|)                            \tag{5}
$$

with multiplicities. Each zero counted makes at least a fixed positive contribution. The gamma contour can be shifted by $\eta=1/4$ past the center for every j. Its error in (5) of the general argument is
$O(d\log(3+d+|t|)H(-1/4)^{N-2})$ with a constant independent of j. The horizontal limit is taken for each j before estimating the resulting formula. Leaving two powers of H for absolute convergence and using (5) gives

$$
 \|D_{N,j}\|_C^2\ll d^2\log^2(3+d)H(B_j)^{2N}.
$$

When $B_j=0$, the weighted Cauchy–Schwarz estimate in [the on-line case](Energy.md) gives the stronger bound

$$
                  \sqrt N\,\|D_{N,j}\|_C^2\ll d^2\log^2(3+d).
$$

Indeed the first factor in Cauchy–Schwarz is $O(d\log(3+d+|t|))$ by (5). For each ordinate $\gamma$ the remaining scaled integral costs $O(\log(3+d+|\gamma|)/(1+\gamma^2))$ after including the logarithm from that first factor. Summing with (5) once more costs $O(d\log^2(3+d))$. This handles arbitrarily close ordinates. All bounds here hold for N above a fixed absolute constant.

### Removing all powers above the primes

The absolutely summed measure from $m\ge3$ has mass $O(d e^{-cN})$. To see it, extract $n^{-1/12}\le e^{-N/24}$ on the support and sum $\sum_{p,m\ge3}(\log p)p^{-5m/12}<\infty$, using the uniform bound $w_N\le1$.

For the squares take the positive measure

$$
 \mu=\sum_p d\,\frac{\log p}{p}w_N(2\log p)\,\delta_{2\log p}.
$$

It dominates the absolute square contribution. The squared norm is at most $\iint e^{-|u-v|}\,d\mu(u)d\mu(v)$. In every unit interval the mass is $O(d\|w_N\|_\infty)$ because $\sum_{p\le x}\log p\ll x$. This last elementary bound follows by bounding the prime product on $(n,2n]$ by ${2n\choose n}\le4^n$ and summing over powers of two. Also $\mu(\mathbb R)\ll d$. Indeed the sum of interval suprema of a nonnegative absolutely continuous density is at most its integral plus the integral of its absolute derivative. The latter is at most two for this convolution, by writing the derivative as a difference of translates of $w_{N-1}$.

Fourier inversion gives $\|w_N\|_\infty\ll N^{-1/2}$ by integration of $|\mathop{\mathrm{sinc}}\nolimits(t/2)|^N$, using a Gaussian bound at zero and geometric decay away from it after retaining two powers for integrability. For each fixed u, sum over unit intervals in v with weight $e^{-|u-v|}$. The result is $O(d/\sqrt N)$. Integrating over u proves an upper bound $O(d^2/\sqrt N)$ on the **squared norm** of the square contribution. This uses no prime number theorem uniform in j.

Consequently the prime-only energies obey

$$
 E_{N,j}\ll d^2\log^2(3+d)H(B_j)^{2N},\qquad
 \sqrt N E_{N,j}\ll d^2\log^2(3+d)\quad\text{if }B_j=0.                 \tag{6}
$$

For a fixed j with $B_j>0$, the transform of the full powers has exponential rate $\log H(B_j)$ by the unique maximum argument of [Energy.md](Energy.md). The norm of the removed part is $O(d N^{-1/4})$. The triangle inequality in both directions therefore gives exactly the same growth rate for the prime-only norm.

### The limit and the quantifiers

Sum (6) with weights $2^{-j}$. The constant is finite. This gives the upper rate in (2) and convergence to zero under simultaneous RH. For each fixed failing degree r, (4) gives the lower rate $\log H(B_r)$. Taking the supremum over r proves (2), even if no degree attains B. In case $B=0$ the lower rate follows simply from nonnegativity. This proves the three-way equivalence.

## What the limit counts under simultaneous RH

At each distinct ordinate let $m_{j,\gamma}$ be its multiplicity within the jth function, with zero for an absent center. The limit is

$$
 \boxed{\displaystyle
 \lim_{N\to\infty}\sqrt N T_N
 =2\sqrt{3/\pi}\sum_{j\ge1}2^{-j}
 \left[\left(m_{j,0}+\frac{(-1)^j}{2}\right)^2+
       \sum_{\gamma\ne0}\frac{m_{j,\gamma}^2}{1+\gamma^2}\right].}       \tag{7}
$$

Indeed the identity
$\chi_j(z^2+z^{-2})=\sum_{r=0}^j(-1)^{j-r}\chi_{2r}(z+z^{-1})$
follows by cancellation of Laurent coefficients. At each fixed j, the square coefficient thus has prime mean $(-1)^j$, with error in its log-weighted summatory function $O_j(X e^{-c_j\sqrt{\log X}})$ by the ordinary prime number theorem and [Thorner, Proposition 2.1](https://arxiv.org/pdf/2002.10450#page=4). Under $y=2\log p$ the subtracted square main term becomes $(-1)^j w_N(y)dy/2$. The prefix partial summation argument of [Energy.md](Energy.md) leaves an error $o_j(N^{-1/4})$ in norm. The full zero terms have negative sign, so the effective central coefficient in the prime-only transform is $-m_{j,0}-(-1)^j/2$. The fixed-function limit follows, and (6) justifies dominated convergence in (4). The half-integer center implies a limit at least $\sqrt{3/\pi}/2$. This score does not measure shared ordinates between different functions. The [two-degree product](Energy.md) retains those cross terms.

## Including the ordinary zeta function

The zeroth character equals 1. It needs a main term. Add to (1) the positive expression

$$
 \iint e^{-|y-z|}\,d\nu_0(y)d\nu_0(z),\qquad
 d\nu_0(y)=w_N(y)\left(\sum_p\frac{\log p}{\sqrt p}\delta_{\log p}(dy)
                         -(e^{y/2}+e^{-y/2})dy\right).
$$

The two exponentials account for the poles of the meromorphic completion at 1 and 0. By the corrected formula in [Energy.md](Energy.md) and the same square estimate this enlarged score tests the classical RH together with the positive powers. The growth formula takes the maximum of B and the ordinary zeta displacement. Keeping the constant character directly in (3) without subtracting the main term would destroy the criterion.

## A finite check and an efficient way to evaluate (1)

[TowerTest.py](../checks/delta/TowerTest.py) and its [receipt](../checks/delta/TowerTest.json) give

$$
                    0.42810816<T_9<0.42810833 .
$$

This is a finite check of (1). No inference about arbitrarily late N follows. The arithmetic uses the same [verified coefficient table and log enclosures](../checks/delta/README.md) as the dip calculation. The script also compares the two methods in floating point for $2\le N\le6$. At $N=6$ the direct evaluation uses 1,022,121 ordered pairs. The two results differ by less than $6\cdot10^{-16}$.

For the interval at $N=9$ compute the first $J=80$ degrees by prefixes, requiring only 80 updates per contributing prime. Here are the error bounds, with scale $S=10^{18}$.

1. Enclose $\sqrt p$ by the integer square root of $pS^2$ divided by S and the next grid point. Obtain a lower endpoint $\tilde b_p$ for $b_p$ and a bound $\delta_p$ for the gap using the nonnegative spline interval in [Dip.py](../checks/delta/Dip.py). Let $A=\sum\delta_p/p,\ C=\sum\tilde b_p/p$, rounding upwards. Approximate $t_p$ towards zero using the upper square root and truncation, with error at most $3/S$ since $|t_p|\le2$.
2. The derivative of $\chi_j$ on $[-2,2]$ has modulus at most $(j+1)j^2$. Pair conjugate terms into $2\cos(m\theta)$ with $t=2\cos\theta$. Each derivative is bounded by $m^2$ since $|\sin(m\theta)|\le m|\sin\theta|$, with endpoints by continuity. At the rounded argument each recurrence step adds an error of at most $1/S$. Its propagation through k further steps is multiplication by $\chi_k$ of that argument, so the total additional error is at most $j(j+1)/(2S)$.
3. The prefix norm of an impulse at p is $1/p$ by telescoping. The triangle inequality puts the error in the combined norm through J below $4[A+(3J^2+J)C/S]$ since $\sum_{j\ge1}2^{-j}(j+1)^2=11<16$. The program rounds the dyadically weighted prefix squares outwards and applies the norm error before squaring back.
4. The remaining energy is at most $(A+C)^2 2^{-J}(J^2+6J+11)$ by summing the same majorant beyond J. This is less than $5.7\cdot10^{-17}$ here. The wider interval in the answer comes principally from the spline rounding allowance.

## Scope of verification

The kernel identity and positive form argument have been checked under Lean 4.37.0 in [Tower.lean](../Tower.lean). The analytic passage to (2), (6) and (7) is a mathematical proof on paper. The finite enclosure uses Python integer arithmetic. I have not proved $T_N\le 1$ for arbitrarily large N.
