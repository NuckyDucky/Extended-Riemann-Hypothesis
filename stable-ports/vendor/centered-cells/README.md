# Centered prime cells and five ways to pass

[FiveVisits.lean](../../../verification/liu-cylinder/research/hankel/FiveVisits.lean) adds the centered prime cylinder to the [four tests](../../../verification/liu-cylinder/research/hankel/MovingChoice.lean). The theorems `five_centered` and `five_split` use prime ideals of a number field and split rational primes of a Galois field, respectively. Both apply to the splitting field of $X^3-X-1$.

For each requested accuracy $R$ fix a real mesh allowance $A$, a finite set of recovery strengths $V$, and a relative window width $\delta>0$. At arbitrarily late stages $j$ it suffices to have *any one* of the following.

1. The prime comparison holds on a coefficient box of height $R\le H\le j$.
2. The Newton Gram test passes.
3. A Dottie recovery box of index $b\ge R$ has area at most $\pi/(16C^2)$ at some $C\in V$ with $C\ge R+1$.
4. The horizontal two-sample comparison passes on a mesh of some box $b\ge R$ with allowance $A$ and additive tolerance $1/(R+1)$.
5. For some $u\ge j$, the actual positive cell sum at $1/2$ over $[u,(1+\delta)u]$ is at most $\exp(u/(R+1))$.

The choices in this list may change with $j$. The Newton cutoff function and row mask are fixed as in the theorem. The triple $(A,V,\delta)$ can vary with $R$. If the field condition fails, the first four tests fail together for all sufficiently large requests and all sufficiently late stages at each fixed request and choice of parameters. Recurring successes would then have to come from the fifth test. As $R$ increases this gives the archived cofinal positive-area condition, which forces the field condition.

The remaining problem is to supply recurring successes arithmetically. The implication from an area estimate to the critical-line statement is already proved in this closure.

## Verification

I checked the 1,449-module source closure with the pinned 4.37 compiler. The local run verified 1,420 reused parent modules against their source and object digests. It compiled the remaining 29, imported the final root and replayed all 270 new declarations in the kernel. The incremental replay listed 121 public theorem entries. Both endpoint theorems reported only `propext`, `Classical.choice` and `Quot.sound`. The import audit found no `Lib`, `OAI` or `OpenAI` module in the environment. The clean-build command below checks the complete closure.

## An optional sixth test

[SixVisits.lean](../../../verification/liu-cylinder/research/hankel/SixVisits.lean) lets a stage pass through the fitted variance of the painted prime row. For a schedule $p$, write $V_j$ for the variance in `PaintSchedule.error` and define

$$
p.\mathrm{Small}\quad\Longleftrightarrow\quad
\forall R\in\mathbb N\quad \exists^\infty j\quad
\frac{\log(1+V_j)}{\log(j+2)}\le\frac1{R+1}.
$$

The same rate inequality at the current stage is the sixth option. The theorem `six_split` gives the exact equivalence for split scores of a Galois field,

$$
\mathrm{SixVisits}(K,p,\ldots)\ \Longleftrightarrow\
\mathrm{DedekindZetaRH}(K)\ \lor\ p.\mathrm{Small}.
$$

Thus adding an arbitrary schedule changes the statement. For example, choosing an empty row at every stage makes $p.\mathrm{Small}$ automatic. The theorem `six_split_of_transfer` explicitly takes $p.\mathrm{Small}\to\mathrm{DedekindZetaRH}(K)$. The [written long-row argument](../../../verification/liu-cylinder/research/hankel/CylinderPair.md) concerns the specific split field and power schedules described there. That analytic transfer has not been formalized here. The variance of individual samples is also distinct from the [maximum over signed prefixes](../../../verification/liu-cylinder/research/hankel/CylinderMoments.md).

The optional plan adds [66 source digests](six-extra.json) to the base plan. On the local 4.37 run I checked the source and compiled object digests of 1,514 prior inputs, then replayed all 35 declarations of `SixVisits` in the kernel. The six reported theorems, including both equivalences above, use only `propext`, `Classical.choice` and `Quot.sound`. No `Lib`, `OAI` or `OpenAI` module appeared in the import audit. To verify this larger plan append `--six` to either command below. Use a separate fresh output directory for a clean replay.

## Reproduction

Use the [pinned compiler and shared package workspace](../../../verification/lean437/README.md). Set `LANDAU` to the `src` directory of [this upstream revision](https://github.com/Deicyde/riemann-hypothesis/tree/ba2a065656ec7c638baa601994de3e0245ff6665/src). Only [16 upstream files](external.json) are read. A dotted module name gives its relative path by replacing dots with slashes and appending `.lean`. The verifier checks the LF-normalized input hashes before one compatibility edit to `landauTails`. The edit projects the first conjunct of set difference in an eventual inclusion.

Run from the repository root with Python 3.11 or newer. The plan checks [the entire closure](closure.json) including the [class field theory](../README.md) and [additional source](../extra-owners/README.md) patches. It requires no compilation. For the second command, `PACKAGES` is the prepared package workspace and `OUT` is a fresh directory.

```sh
python -I -B stable-ports/vendor/centered-cells/verify.py --landau-root "$LANDAU" --plan
python -I -B stable-ports/vendor/centered-cells/verify.py --landau-root "$LANDAU" --package-root "$PACKAGES" --out "$OUT"
```

The build rejects imports from `Lib`, `OAI` and `OpenAI`. It uses the ordinary Lean kernel. The [source checker](verify.py) does not download packages or change the upstream sources.
