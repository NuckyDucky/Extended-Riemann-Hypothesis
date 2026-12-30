# What does the last bit buy me?

When I reduce an integer modulo $q$, I lose the distinction between $a$
and $a-q$. I wanted to know whether I could read that distinction from
the arithmetic itself, what I could charge for it, and whether the same
bit would keep earning that price at later scales.

This is a written comparison. The [independent Lean scope](../../lean437/scopes/grand-rh.json)
does not replay the historical price or signed-window dependencies.
I give the finite calculations here and state the inputs I use for the
late-scale conclusion.

## Two readings at every prime

Let $q\ge5$ be prime. I use squarefree products of $2R$ distinct primes
$p\ne23$ for which $X^3-X-1$ has [no root modulo $p$](../../../validation/dottie-score/dedekind-mixed-theta/Discriminant23CubicRootTrace.lean).
I call $R$ the rank. On this squarefree support my two multiplicative
rows have local entries $3$ and $-3$. I add them, subtract twice the
convolution unit, then divide by nine. This gives zero at the empty
product and $2\cdot9^{R-1}$ at positive rank. The layer I read is

$$
 V_D(0)=0,\qquad V_D(R)=2\cdot9^{R-1}\prod_{j=1}^D(4^R-4^j)
 \quad(R\ge1).
$$

Adjoining a fresh pair increases $R$ by one. All the arguments below
use the rank formula, so any realization by primes needs the indicated
squarefree products and fresh pairs.

Set $D=\mathop{\mathrm{ord}}\nolimits_q(4)\ge2$, $B=4^D-1$, and
$Y(R)=(V_D(R)/B)\bmod q$. For $R=kD+s$ with $1\le s\le D$, the factor
at $j=s$ is $4^s B\sum_{i=0}^{k-1}4^{Di}$. The division is exact,
including when $q^2\mid B$. Modulo $q$ the other factors multiply to
$D(4^s)^{D-1}$ by differentiating
$\prod_{j=1}^D(X-4^j)=X^D-1$ at $4^s$. Hence

$$
 Y(R)=2D\,9^{R-1}k,\qquad
 C(R)=Y(R+D)-9^D Y(R)=2D\,9^{R+D-1}\pmod q .
$$

I keep $Y(R+D)$ visible. Put $o=\mathop{\mathrm{ord}}\nolimits_q(9^D)$, and take
$m=o,2o,\ldots,qo$. These $m$ run through every residue because
$o\mid q-1$. Writing $u=2D\,9^{D-1}$, I get

$$
\begin{array}{c|cc}
 R &Y(R+D)& C(R)\\ \hline
 mD   &um&u\\
 mD-1 &um/9&u/9
\end{array}
\qquad\text{in }\mathbb F_q .
$$

Both rows cover the field and $u\ne u/9$ since $q\nmid 8u$.
For each visible residue $a$ I may therefore choose one rank in each
row. I use $b=0$ if $C=u$ and $b=1$ otherwise. My integer reading is
$x(a,b)=\bar a-qb$ with $0\le\bar a<q$. It takes every value from
$-q$ through $q-1$ exactly once on the chosen labels. Its reduction is
$a$. The decoder needs only the two readings.

## A short ladder at 101

Here I divide $V_{50}$ by **101**. Modular exponentiation gives
$4^{50}\equiv9293\pmod{101^2}$, $4^{25}=9^{25}=-1$,
$4^{10}=95$, $9^{10}=84$ modulo 101. Thus both orders are 50
and $(4^{50}-1)/101\equiv92$. The preceding formula reduces to

$$
 d(r)=\frac{V_{50}(r+50)}{101}\bmod101
     =9^r\lceil r/50\rceil\bmod101\quad(r\ge0).
$$

Set $d(r)=0$ for negative indices. I read the quotient digits at
ranks $R,R+49,R+50$ for $0\le R\le201$. Those are
$A=d(R-50),\ U=d(R-1),\ Z=d(R)$. The **middle** digit $U$ is visible.
Compute $C=Z-A$ and $h=9UC^{99}$ modulo 101. At $R=0$ all three
digits vanish. At $R\ge1$ subtraction gives $C=9^R$ and
$h=\lceil(R-1)/50\rceil$.

I subtract 101 from $U$ exactly when $C=0$ or $h\in\{3,4\}$.
Ranks zero and one give $-101$ and $0$. For each $h=1,2,3,4$,
the fifty ranks in that band give $U=h\,9^{R-1}$. The powers of 9
are exactly the nonzero squares, and 2 and 3 are nonsquares
($2^{50}=3^{50}=-1$ modulo 101). Thus bands 1 and 2 cover all
nonzero digits once. Bands 3 and 4 do the same with the opposite sign
choice. This proves the 202-label bijection without a witness table.

I can also use two digits of a **single** quotient. Keep the first,
subtracting 101 when the second digit is a nonzero square. Here is an
exact finite check. Reducing the numerator modulo $101^3$ keeps both
digits after division. The index $r$ starts fifty ranks above zero.

~~~python
q=101
mod=q**3
def digits(r):
    x=pow(4,r+50,mod)
    v=2*pow(9,r+49,mod)
    for j in range(1,51):
        v=v*(x-pow(4,j,mod))%mod
    assert v%q==0
    return v//q
def label(r):
    y=digits(r)
    return y%q - q*(pow(y//q,50,q)==1)
assert digits(0)==0 and digits(5001)==909
assert {label(r) for r in range(648)} | {label(5001)} == set(range(-101,101))
~~~

## The charge for one bit

I use the [ordered comparison's gain convention](../../liu-cylinder/research/ordered23/comparison/README.md).
For this step I fix a digit datum for the splitting field $K$ of
$X^3-X-1$, including a residue map $\mathcal O_K\to\mathbb F_q$.
The arithmetic argument alone makes no assertion that such a map
exists for every $q$.
At each site of a finite set $S$ I put copies of the two chosen readings.
They distinguish all $2q$ labels. Let $H$ be the hull of $S$, $f$ the
final site, and

$$
 \Delta w=w(H\vee\mathop{\mathrm{seg}}\nolimits f)-w(H).
$$

I use one low signal $x$ with cell $H$ and destination $f$, and one
final output $b$. The low contributes its residue $a$ at $f$.
Together $a,b$ distinguish the original labels, so the final view is
exactly a copy of the full label on $S\cup\{f\}$.

The price rules I need are that copies of $N$ distinguishable labels
on a hull of width $w$ cost $w\log N$ and that this low costs
$\Delta w\log q$. Gain is the final cost less the initial cost and
the low charge, divided by the number of outputs. Here there is one.
Consequently

$$
 g=(w(H)+\Delta w)\log(2q)-w(H)\log(2q)-\Delta w\log q
   =\Delta w\log2 .
$$

This identity uses the layout alone. A zero gap gives zero gain.
The log-width bounds for $x$ and $b$ are $\log q$ and $0$ because
every embedding fixes these integers. The [earlier binary example](../../liu-cylinder/research/ordered23/comparison/BitPrice.lean)
uses an empty low family and a different layout.

## What survives at late scales?

Here I take the historical [width limit](../../liu-cylinder/research/ordered23/comparison/WidthLimit.lean)
as an input for the sextic splitting field. Fix the digit datum with
prime $q$, the scale parameters and the allowance index. Use a compatible
global price at an embedding satisfying the product formula and its
residue price. For each fixed $\epsilon>0$, eventually along the stated
large-scale filter, an admissible array with a nonempty finite label set,
finitely many lows and $n>0$ outputs satisfies

$$
 h\ge0,\quad |\sigma(y_j(e))|\le e^h\ \text{for every }j,e,\sigma,\quad
 h+R_\epsilon(m)\le m\log(q)/6
 \quad\Longrightarrow\quad g\le5\epsilon .
$$

Here $\sigma$ ranges over the complex embeddings. With fixed inner radius
$r>0$, [the reserve](../../liu-cylinder/research/ordered23/comparison/ReverseBudget.lean)
is $R_\epsilon(m)=2+A(B(B(m^3)))$, where
$A(t)=2+2\log(1+9t/\epsilon)$ and $B(t)=\lceil6A(t)/r\rceil$.
It is [sublinear](../../liu-cylinder/research/ordered23/comparison/ReserveLimit.lean).
Taking $\epsilon=\eta/10$ shows that gain $g\ge\eta>0$ forces
some output at some label and embedding to exceed

$$
 \exp\!\big(m\log(q)/6-R_{\eta/10}(m)\big)
$$

in modulus. Otherwise the exponent gives a common nonnegative log-width
bound eventually, forcing $g\le\eta/2$. In particular a gap bounded
below by $\delta>0$ would give $\eta=\delta\log2$ for my bit and is
incompatible with late admissibility. This inference assumes a compatible
price pair exists. It does not supply that pair or the scales.

The same lower bound applies to a replacement with the same number of
outputs if it recovers the old outputs given the existing final-site
information and passes the required tag tests. Indeed
[recoding monotonicity](../../liu-cylinder/research/ordered23/comparison/RecodePrice.lean)
gives at least the original gain. Under the assumed small-width bound
the replacement also meets the admissibility height allowance
$m\log(q)/6+C\sqrt{\log m}$, and the low conditions are unchanged.

For example, take $y_j=a_j+c_j b_j$ with binary $b_j$ and replace it
by $\beta_j b_j$ with $\beta_j\ne0$. In each good tag test, constants
pass and the passing subspace is linear. If the reduced $c_j$ is nonzero
I can subtract the constant and divide. If it vanishes, it suffices
that the reduced $\beta_j$ vanish too. The latter follows whenever
$c_j\mid q^\ell\beta_j^t$ for some nonnegative integers $\ell,t$,
since **these tag reductions keep $q$ nonzero**. I may set the replacement
to zero on lanes constant on every old final-site fiber. The recovery
still works there. Thus some $\beta_j$ on a lane that varies inside an
old fiber must exceed the same bound in some embedding. Merely enlarging
a scalar in a redundant lane cannot meet this requirement.

## A separate use of signs in a prime window

A signed prime sum has a different test. I record it separately so the
bit calculation cannot be mistaken for an estimate on that sum.
For $0<h\le1/10$ put
$$
 T_h(u)=(e^{-|u|/2}-e^{-h+|u|/2})_+,\qquad
 J(y)=\sum_p\sqrt p\,w_p T_h(y-\log p)
$$
with real weights. One choice for a prime trace $a_p$ is
$w_p=-a_p(\log p)(1-1/p)/p$. Suppose for $\Re z>1$ I have
absolute convergence and
$$
 \sum_p w_p p^{1/2-z}=c f'(z)/f(z)+E(z),
$$
where $c\ne0$, $E$ is holomorphic on $\Re z>0$, and $f$ is entire and
zero-free on $\Re z\ge1/2$ and on the positive real axis. These are inputs.

The Laplace transform of $J$ is the displayed expression times
$\prod_{\pm}\int_0^h e^{(\pm z-1/2)v}\,dv$. This follows by taking the
difference of two integration variables on $[0,h]^2$ with density
$e^{-(v+w)/2}$. The tents lie in $y>0$ and the multiplier never vanishes
on $0<\Re z<1/2$. Thus every zero there gives a simple transform pole
by the [logarithmic-derivative formula](../../../validation/dottie-score/dedekind-mixed-theta/DyadicLogResidue.lean).

For $M_k(t)=\int_0^\infty J(y)e^{-(\sigma+it)y} y^k\,dy/k!$,
absence of zeros on $\Re z>0$ is equivalent to this condition. For
each $0<\theta<1/2$ there is $\sigma>2$ such that for each real $t$
there is $C_t>0$ and, for every $\lambda>0$, arbitrarily large $k$ with
$$
 |M_k(t)|+\Re M_k(0)\le C_t e^{\lambda k}(\sigma-\theta)^{-k}.
$$
With no poles this follows by Cauchy's estimate. If a pole lies right
of $\theta$, choose $t$ so the nearest pole to $\sigma+it$ is unique
and closer than both $\sigma-\theta$ and the distance to the nearest
pole from $\sigma$. To see this, align with a nearest pole from
$\sigma$ if its distance is at most $\sigma-\theta$, otherwise with the
given pole. The first move strictly improves distance because there is
no real pole. Perturb slightly to avoid ties. The resulting simple pole
at distance $d$ gives $|M_k(t)|\sim c_0d^{-k}$ for some $c_0>0$ by
subtracting its principal part. The zero-frequency term is exponentially
smaller, contradicting the bound for small $\lambda$.

A sufficient input is that for every $0<\kappa<1/2$ some fixed
$\delta>0$ allows arbitrarily large $U$ with
$\int_U^{(1+\delta)U}J_+(y)\,dy\le e^{\kappa U}$.
Indeed the moment left side is bounded by twice the positive-part
moment. Choose $\kappa<\theta$, then large fixed $\sigma$ and
$k=\lfloor\sigma(1+\delta/2)U\rfloor$. After multiplication by
$(\sigma-\theta)^k$ the inside contribution is at most
$2e^{\kappa U}(1-\theta/\sigma)^k$.
Outside, $|J(y)|\ll e^{2y}$ by absolute convergence at 2. The resulting
bound is a constant times $((\sigma-\theta)/(\sigma-2))^k$ times the
outside probability of a gamma variable of shape $k+1$ and rate
$\sigma-2$. For large $\sigma$ the endpoints lie fixed relative distances
on opposite sides of its mean. The probability is $O(e^{-c_\delta k})$
by applying the exponential moment $(1-t/(\sigma-2))^{-k-1}$ to each
tail with $t$ a small signed fraction of the rate. Increasing $\sigma$
makes the prefactor's exponential rate smaller than $c_\delta$.
This proves the implication. Establishing the prime-window bound
requires separate arithmetic.
