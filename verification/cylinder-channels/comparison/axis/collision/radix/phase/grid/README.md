# Recover two field functions from one finite array at each stage

The [all-field theorem](FiniteGridERH.lean) uses a single sequence of finite polynomials. Each polynomial depends on a list of $k+1$ samples at positions chosen before the number field is known. Given two fields, we can store their two lists together in a $12(k+1)$-entry array. [The fixed-disk estimate](estimates/PacketDisk.lean) controls the error of both reconstructions at once.

Read [the two arguments in order](../ARGUMENTS.md) for the proof from the zero to the prime comparison and back. This page works through the part that changes. The [exact example](disk_demo.py) is short enough to run without Lean.

## What the samples contain

Let $x_n=1-1/n$ for $n\ge8$. At position $n$ use the real Dottie square, the first $4^n$ conjugate pairs of nonreal squares and the given entire correction $E(x_n)$. Sum the powers of the squares with exponent $-x_n$ and subtract the correction to obtain $R_n$. For a number field $K$ of degree $d_K$ use the ideal counts $a_K(m)$ to form

$$
I_{K,n}=\sum_{1\le m<4^n}a_K(m)m^{-2x_n},\qquad
u_K(n)=\left(\frac{R_n}{I_{\mathbb Q,n}}\right)^{d_K}
          (2x_n-1)I_{K,n}.
$$

The root data and the rational denominator are common to all fields. The ideal counts distinguish the fields. The [prefix estimates](../prefix/README.md) show that eventually

$$
|u_K(n)-H_K(x_n)|\le C_K2^{-n},\qquad
H_K(s)=A(s)^{d_K}f_K(2s),\quad
A(s)=2\pi^{-2s}(2^{2s}-1).
$$

Here $f_K$ is the entire continuation of $(z-1)\zeta_K(z)$. Continuation supplies the function used to prove the error estimate. Its values and derivatives are absent from the formula for the samples. Precision here assumes the specified roots, correction and ideal counts. The count of sampled positions is distinct from the work needed at each position.

## What the matrix estimate buys

For an entire function $H$ write $a_j=H^{(j)}(1)/j!$ and $M_H=\sum_j|a_j|$, finite by absolute convergence at $s=2$. Suppose $u$ approximates $H$ at the same points with eventual error at most $C2^{-n}$. We want a polynomial in $s-1$ at stage $k$. For each order $j\le k$, put $m=j+1$ and set

$$
V^{(j)}_{ir}=(-1/i)^r,\qquad 1\le i\le m,\quad 0\le r\le j,
\qquad
B_{j,n}(u)=n^j\sum_{i=1}^m ((V^{(j)})^{-1})_{ji}u(in).
$$

Each order uses its own square matrix. All the matrices use initial segments of a single list. Since $x_{in}-1=-1/(in)$, the inverse row kills every term of order below $j$ and returns $a_j$ exactly on the Taylor polynomial through $j$. The [earlier reconstruction](../recovery/README.md) takes a limit at each fixed order before summing the series. Letting $k$ increase in one polynomial requires control of how the rows grow.

For distinct $a,b$ in $\{1,\ldots,m\}$, the separation is $|a-b|/(ab)\ge m^{-2}$, and all nodes have norm at most one. These are the hypotheses of [the upstream inverse bound][inv] at height $h=\log(m^2)$. [FiniteGridBound](FiniteGridBound.lean) applies it. The bound on a single entry is $\exp(m(2h+1))$, hence the sum of absolute values of one row is at most

$$
B_j=m\exp(m(2h+1))=m^{4m+1}e^m.
$$

The Taylor tail at $x_{in}$ is at most $M_H n^{-(j+1)}$. Multiplying by $n^j$ leaves at most $M_H/n$. The measurement error is amplified to at most $Cn^j2^{-n}$. [FiniteGridError](FiniteGridError.lean) therefore gives

$$
|B_{j,n}(u)-a_j|\le (C+M_H)B_j(n^j2^{-n}+1/n).
$$

The [stored paths](evidence/build.json) under `shared` explain how one upstream identity does two jobs in this very proof.

| Start in the proof | What is interpolated | Where the identity enters |
|---|---|---|
| `Recovery.control_of_matrix` | A family of linear forms for the cost of revealing one more piece of information | `AxisCollision.wins`, `OrbitContext.from_circuits`, [Witt interpolation][witt] and `eval_mvL_grid` |
| `FiniteGrid.two_limits` | Samples of one field function along the reciprocal grid | `coefficient_error`, `inverse_entry` and `vandermonde_inv_eq_lagrange` |

Both chains reach [`vander_mul_lagrange_of_le`][vander]. One uses the exact evaluation identity. The other also needs a size estimate on the inverse. These are direct theorem-body references. The Python verifier checks the two branches against a newly supplied graph with `--graph`.

## One schedule for all fields

For each degree $k$, choose the least integer $n=n_k\ge k+8$ satisfying

$$
\sum_{j=0}^{k}B_j k^j(n^j2^{-n}+1/n)<2^{-k}.
$$

For fixed $k$ the left side tends to zero. This choice depends only on $k$. Use exactly the positions $n_k,2n_k,\ldots,(k+1)n_k$ and define

$$
P_k(u;s)=\sum_{j=0}^{k}B_{j,n_k}(u)(s-1)^j.
$$

The condition $n_k\ge k+8$ eventually puts all the samples past the accuracy threshold of a given field. For all sufficiently large $k$ the following bound then holds throughout $|s-1|\le k$,

$$
\left|P_k(u;s)-\sum_{j=0}^{k}a_j(s-1)^j\right|
  \le(C+M_H)2^{-k}.
$$

The comparison here is to the Taylor polynomial. At each fixed complex point the Taylor polynomials converge to $H$. Thus [FiniteGridLimit](FiniteGridLimit.lean) proves $\lim_k P_k(u;s)=H(s)$. This replaces the order-by-order limits by a single limit. In particular

$$
\lim_k P_k(u_K;s)=\widehat H_{u_K}(s)=A(s)^{d_K}f_K(2s).
$$

The middle term is the reconstructed series from [RecoverySeries](../recovery/RecoverySeries.lean). Lean proves the two limits coincide by identifying each with the same entire model.

## Two functions from one array

Take the two turn slots $p,q$ from the [joint matrix construction](../recovery/RecoveryPacket.lean). Let $v_b$ be a cylinder row and $d_b$ its normalized dual, so $d_b^T v_c=\mathbf1_{b=c}$. At stage $k$ put the two series in the same array,

$$
Y_{ic}=u(in_k)v_p(c)+v(in_k)v_q(c),\qquad
1\le i\le k+1,\quad 1\le c\le12.
$$

Order $j$ uses the first $j+1$ rows of $Y$. Projecting against $d_p$ and $d_q$ recovers each input list exactly, since the other slot contributes zero. Apply the inverse row in the same sum. The two outputs are exactly $P_k(u;s)$ and $P_k(v;s)$ at every finite stage. Only $Y$, the slot, the stage and the evaluation point are arguments to `decode`.

To bound the **full error on a fixed disk**, take any $R\ge0$. Put $M_H(R)=\sum_j |a_j|(2R)^j$, finite by absolute convergence at $1+2R$. For $|s-1|\le R$ each omitted Taylor term has norm at most $2^{-k}|a_j|(2R)^j$ because $j>k$. Add that tail to the grid error when $k\ge R$, and do the same for the other field. [`PacketDisk.fields`](estimates/PacketDisk.lean) gives, for any two number fields $K,F$ and each fixed $R$, a constant $L\ge0$ such that eventually

$$
\forall |s-1|\le R,\qquad
|P_k(u_K;s)-H_K(s)|+|P_k(u_F;s)-H_F(s)|\le L2^{-k}.
$$

Only the schedule is common to every field. The constant and the starting stage can depend on both fields and on $R$. This estimate concerns the two functions separately. Dividing by a function near one of its zeros would require further control.

## Return to the prime comparison

[FiniteGridERH](FiniteGridERH.lean) uses the equality of the two limits in two places. First it licenses the field function as an input to the relative argument. Second it identifies its positive-half-plane zeros with those of $f_K(2s)$.

In the relative argument, restore each pole and divide the upper reading by the $t$-th power of the base, where $t=[K:F]$. The common factor cancels because $d_K=td_F$. The order difference controls the residue of a mean over nonidentity automorphisms. In the degree-24 layer the denominator is $24(3-1)=48$. The quotient has order $2$ at $s=1/2$, giving $1/24$ there. A zero of order $h$ upstairs over a nonzero base gives $h/48$.

The same joint matrix pairing gives the equality tensor as the trace of a matrix product. The compression bound and the digit construction then control the signed determinant on all scales for arbitrarily large powers. An offending zero forces a failure at some scale at every sufficiently large power. Choose a controlled power past that threshold. This gives the contradiction on that very scale. [Part II of the guide](../ARGUMENTS.md#part-ii-the-super-zeta-and-prime-cylinder-route) gives the rational start, the field layers and the descent.

Thus every zero of the limiting field function with positive real part has real part $1/4$. The factor $A$ never vanishes there. Set $z=2s$ to get the critical-line conclusion $\Re z=1/2$ for $f_K$. No operation in this proof takes the zeros of finite polynomials as a certificate for all zeros of the limit.

## A criterion stated entirely with the polynomials

Choose a nonempty compact set $S$ in $\Re s>0$ that avoids the line $\Re s=1/4$. [GridSeparation](estimates/GridSeparation.lean) proves that the following statement, for all number fields $K$ and all such sets $S$, is **equivalent to the all-field ERH statement**.

$$
\exists \delta>0,\ \exists k_0,\ \forall k\ge k_0,\ \forall s\in S,
\qquad |P_k(u_K;s)|\ge\delta.
$$

For the forward argument, a continuous nonvanishing function on $S$ has a positive minimum modulus. Enclose $S$ in a fixed disk centered at one. The full error estimate eventually costs less than half the minimum, giving one lower bound for all points and all later stages. Conversely apply the bound on a singleton and pass to the pointwise limit. Both $\delta$ and $k_0$ may depend on $K,S$. Merely checking that a few polynomials have no zeros in $S$ would omit the uniform margin and the quantifier over all later stages.

[FieldTargetCheck](estimates/FieldTargetCheck.lean) derives the explicit strip formulation with nonvanishing at one. It then applies [the conditional rational specialization][rational] to obtain Mathlib's `RiemannHypothesis`. These results are consequences of the field argument.

## Run the finite calculation

Run `python -B -X utf8 disk_demo.py` with Python 3.10 or newer. The [example](disk_demo.py) uses exact fractions and the [two cubics](../recovery/README.md#try-it-with-two-cubics). It prints a rounded bound after comparing exact fractions. At degree three a single $4\times12$ array gives both cubic coefficients $7$ and $-5$. The sum of the two coefficient errors in absolute value, summed over all orders, is less than $4.6\times10^{-14}$. On the unit disk this bounds the sum of the two polynomial errors pointwise. All ten unused slots read zero.

The Lean definition of $n_k$ uses a least integer satisfying a real inequality. A separate [integer certificate](estimates/Dyadic.lean) supplies a sufficient index without comparing transcendental quantities. Define

$$
U_k=\sum_{j=0}^k 3^{j+1}(j+1)^{4(j+1)+1}k^j .
$$

For $n=2^\ell$ verify three integer conditions,

$$
n\ge k+8,\quad n\ge\ell(k+1),\quad n>2^{k+1}U_k.
$$

The second implies $n^{j+1}\le2^n$ through order $k$. Consequently $n^j2^{-n}\le1/n$. The inequality $e<3$ bounds the sum in the stage condition by $2U_k/n$, which is strictly below $2^{-k}$. Thus $n_k\le n$. The program uses this sufficient $n$ directly. Lean checks the following nine certificates with `decide +kernel`.

| Degree $k$ | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Exponent $\ell$ | 3 | 15 | 31 | 50 | 70 | 92 | 116 | 140 | 165 |

These are conservative bounds for the grid inequality alone. At $k=3$ the sample index is $2^{50}$ and the last position is $4\cdot 2^{50}$. Sampling an actual field there would require the prefix cutoff $4^{4\cdot 2^{50}}$ at the last position. This is why the example evaluates two polynomials directly. It makes no numerical claim about a zeta zero.

## Verification and attribution

For a fresh offline kernel check, run `python -I -B standalone/verify.py` at the repository root. The [verification guide](../../../../../../../../standalone/README.md) covers the complete proof export and the source archive. The historical build below can use the bundled [OpenAI sources](../../../../../../../../vendor/openai-math/lean) as its `--upstream` directory.

[`FieldTarget.FiniteGrid.supplied_erh`](FiniteGridERH.lean) has type `ExtendedRiemannHypothesis.Statement` with no additional theorem hypotheses. [FiniteGridPaths](FiniteGridPaths.lean) checks the underlying all-field formula by definitional equality and tests eight chains of direct theorem-body references. The [build record](evidence/build.json) has four module replays and 23 axiom reports. The [graph report](evidence/report.json) follows 216 named paths and checks 322 exclusions including the previous assembled ERH theorem. The [trust-zero replay](evidence/replay.log) reports `BODY_EQUAL` with 164,731 declarations in 5,491 modules and only `propext`, `Classical.choice` and `Quot.sound`. [Staging](evidence/manifest.json) includes 993 source modules, of which 942 have [objects used by this proof](evidence/replay.json).

The separate [estimates](estimates/checks.json) have four module replays and 21 axiom reports. They cover the fixed-disk inequality, integer examples, compact-set criterion and the strip and rational conclusions. They are outside the closure of the ERH theorem.

This proof reuses [OpenAI math][upstream] under [Apache 2.0](../../../../../UPSTREAM-LICENSE). The [previous proof](../recovery/README.md) and this one both import 798 OpenAI modules. The earlier proof reaches declarations from 760 of them, the new one from 761. [MatrixApprox.Defs][defs] supplies the six additional declarations for coordinate matrices and norm bounds. The inverse bound comes from a file already used for interpolation. The methods for the analytic continuation, the price comparison, the tensor compression and the digits remain credited in [the guide](../ARGUMENTS.md).

Run the first three checks in this directory to validate the records. The fourth prints the direct paths from a supplied graph. The last two commands rebuild from the [pinned suppliers](../../../../README.md) and then check the supporting results separately. Keep the suppliers on `LEAN_PATH` and prepend the new build's `lib` directory before the last command. Use the `ReplayOne.lean` from `verification/stable-prime-horn-all-ranks`.

```sh
python -B -X utf8 verify_grid.py
python -B -X utf8 verify_grid.py --path OAI.NumberTheory.Transcendence.Grid.small_vandermonde_inv
python -B -X utf8 estimates/verify_estimates.py
python -B -X utf8 verify_grid.py --graph /path/to/grid-graph.ndjson
python -B -X utf8 verify_grid.py --upstream /path/to/math/lean --prepare /path/to/new-directory --build
python -B -X utf8 estimates/verify_estimates.py --rebuild /path/to/ReplayOne.lean
```

[inv]: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Shared/Grid/Vandermonde.lean#L243-L246
[vander]: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Shared/Grid/Vandermonde.lean#L67-L75
[defs]: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/MatrixApprox/Defs.lean
[witt]: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Marginal/WittInterpolation.lean
[upstream]: https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1
[rational]: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Rational.lean#L84-L92
