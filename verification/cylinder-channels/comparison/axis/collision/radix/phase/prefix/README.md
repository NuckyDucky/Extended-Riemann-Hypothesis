# How much of a root sum is enough?

[PrefixERH](PrefixERH.lean) treats readers who see only finite prefixes of the two conjugate branches and the ideal counts. They also receive the exact entire correction $E$ at the sampling points. This page gives the formula, the error calculation, the reason a sparse sequence suffices and the route from those data to the all-field zero statement.

## A sample at level n

Fix a number field $K$ of degree $d$ and set $x_n=1-1/n$, $N=4^n$, for $n\ge8$. Write $\delta$ for the positive solution of $\cos\delta=\delta$ and $u_j$ for the unit-spectrum representative at level $j+1$. Take complex powers **after** squaring, on the branch used in [UnitSpectrum](../../../../../../../../lean-ideal73/SuperZeta/UnitSpectrum.lean).

$$
\begin{aligned}
R_n &=(\delta^2)^{-x_n}+\sum_{0\le j<N}
    \left[(u_j^2)^{-x_n}+(\overline{u_j^2})^{-x_n}\right]-E(x_n),\\
I_{F,n} &=\sum_{1\le j<N} a_F(j)j^{-2x_n},\qquad F=\mathbb Q,K,\\
V_{K,n} &=\left(\frac{R_n}{I_{\mathbb Q,n}}\right)^d(2x_n-1)I_{K,n}.
\end{aligned}
$$

Here $a_F(j)$ counts integral ideals of norm $j$. Lean sums over indices $0,\ldots,N-1$ with the ideal term at zero defined to be zero. See [PrefixCut](PrefixCut.lean) and [FieldTarget.Prefix.value](PrefixLimit.lean).

For example at $n=8$, $x_n=7/8$ and $N=65{,}536$. The root sum takes one real square and $65{,}536$ conjugate pairs, or $131{,}073$ powers. Each ideal sum uses positive norms through $65{,}535$. For the rationals the two equal ideal sums cancel, leaving $3R_8/4$. The factor $1/256$ below multiplies a tail constant. It is not a numerical bound on the final sample error by itself.

## The two tails have the same discount

For $j\ge N$, the real-part bound on the upper branch gives $\|u_j\|\ge j+1$. Both branches have the same norm. As $2x_n\ge 7/4$, the difference from $5/4$ is at least $1/2$. Thus

$$
\|u_j^2\|^{-x_n}\le N^{-1/2}\|u_j^2\|^{-5/8},\qquad
a_F(j)j^{-2x_n}\le N^{-1/2}a_F(j)j^{-5/4}.
$$

Since $N^{-1/2}=2^{-n}$, the root tail is bounded by $2^{-n}$ times $2\sum_j\|u_j^2\|^{-5/8}$ and the ideal tail by $2^{-n}$ times $\sum_{j\ge1}a_F(j)j^{-5/4}$. Both majorants converge. In Lean the nonzero value of the Dedekind zeta to the right of one also rules out the default zero of a nonsummable series.

[PrefixRate](PrefixRate.lean) tracks an approximation, its error and the limit of the full values. Products, fixed powers and inversion at a nonzero limit preserve this error rate. Here the denominator tends to $\zeta(2)\ne0$. For the [entire function from the exact series](../series/README.md),

$$
H_K(s)=\left[2\pi^{-2s}(2^{2s}-1)\right]^d f_K(2s),
\qquad f_K(z)=(z-1)\zeta_K(z)\quad(\Re z>1),
$$

we therefore obtain $\left|H_K(x_n)-V_{K,n}\right|\le B_K 2^{-n}$ for all sufficiently large $n$. The proofs give the two individual tail estimates from $8$ onward. The combined bound has an unspecified starting index and an existential constant depending on the field.

## Why sparse agreement suffices

Take **any entire function** $H$ for which some fixed $C\ge0$ works for unboundedly many $n$,

$$
|H(x_n)-V_{K,n}|\le C2^{-n}.
$$

The constant and indices can differ between candidates. Compare each to $H_K$, whose bound holds eventually. If $H-H_K$ has finite order $k$ at $1$, write the difference as $(s-1)^k g(s)$ there, with $g(1)\ne0$. Along the good indices this gives

$$
0<\tfrac12|g(1)|\le |g(x_n)|\le (C+B_K)n^k 2^{-n}\longrightarrow 0.
$$

The finite-order case is impossible. Equality near one extends to the whole plane. This proves [rigidity, the equivalence with exact series data, and uniqueness](PrefixLimit.lean). The argument even permits two candidates to use disjoint subsequences. It does require unboundedly many finite readings. A single finite list has no such consequence here.

## What locates the zeros

The [quarter-line assertion](PrefixERH.lean) quantifies over every number field and every entire function passing the sparse test. Every zero with positive real part has real part $1/4$. The equivalence with exact data runs in both directions in the proof of the standard all-field statement.

The [series argument](../series/SeriesTower.lean) restores the pole and measures the order of the relative quotient. A nonzero order above a cleared base forces a prime excess on some scale at every sufficiently late power. The [matrix obstruction](PrefixERH.lean) feeds the price and digit comparison. This yields arbitrarily late powers at which **all** scales and directions pass. The determinant bound and the excess contradict one another on the same scale. The rational start, the two layers of the distinguished cylinder, Galois overfields and descent give the result for all fields. See [both arguments in order](../ARGUMENTS.md) for the full comparison and field steps.

The tail estimate and analytic uniqueness identify the function. The zero-location proof still uses the arithmetic and tensor estimates. The exact inputs include the correction and the root locations. The term counts above do not estimate the cost of computing them or the error of floating-point arithmetic.

## Replay and attribution

The [build record](evidence/build.json) contains four module replays and 34 axiom reports. The [trace](evidence/report.json) follows 172 theorem paths and checks 279 exclusions. In particular it reaches `iff_series`, `rigidity`, `root_term`, `ideal_term`, the original root-sum theorem and the cylinder product. It excludes the previous terminal theorem `FieldTarget.Series.supplied_erh`. The [empty-environment replay](evidence/replay.log) checks a closure of 164,592 declarations in 5,480 modules at trust zero. It returns `BODY_EQUAL` for `ExtendedRiemannHypothesis.Statement` with only `propext`, `Classical.choice` and `Quot.sound`. See the [983-module staging manifest](evidence/manifest.json) and [931-object receipt](evidence/replay.json).

Run in this directory. The last command uses the [pinned suppliers](../../../../README.md) and a new output directory.

```sh
python -B -X utf8 verify_prefix.py
python -B -X utf8 verify_prefix.py --path FieldTarget.Prefix.root_term
python -B -X utf8 verify_prefix.py --path FieldTarget.Prefix.rigidity
python -B -X utf8 verify_prefix.py --upstream /path/to/math/lean --prepare /path/to/new-directory --build
```

The proof uses [OpenAI math](https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1) under [Apache 2.0](../../../../../UPSTREAM-LICENSE). Across the exact and finite versions the same 760 of the 798 imported OpenAI modules contribute to the checked proof.
