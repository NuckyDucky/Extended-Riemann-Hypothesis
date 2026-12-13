# From convergent root samples to every number field

[SeriesERH.lean](SeriesERH.lean) proves the [all-field statement](SeriesPaths.lean) through a theorem about entire functions determined by samples. This is the version in which the actual convergence theorem for the squared Dottie roots lies inside the proof. It also uses arithmetic data from the field being tested.

## What to measure

Take the distinguished square and the two conjugate squares from every positive level of the [unit spectrum](../../../../../../../../lean-ideal73/SuperZeta/UnitSpectrum.lean). Use the complex powers in that source. Let $E$ be the entire correction at coupling one, and let $a_K(m)$ count integral ideals of norm $m$ in the field $K$. Write $d_K=[K:\mathbb Q]$. At any $s$ with $1/2<\Re s<1$ form

$$
R(s)=\sum_j \lambda_j^{-s}-E(s),\qquad
I_K(s)=\sum_{m\ge1} a_K(m)m^{-2s},\qquad
V_K(s)=\left(\frac{R(s)}{I_{\mathbb Q}(s)}\right)^{d_K}(2s-1)I_K(s).
$$

These expressions are the [definitions of raw and sample](SeriesData.lean). They use the series on their convergence domains. The rational ideal count is one at every positive norm. At $K=\mathbb Q$ the formula simplifies to $(2s-1)R(s)$. In a higher field, $I_K$ supplies the field-specific information.

For a concrete set of observation points one can take $s_j=1/2+1/(j+3)$ for $j=0,1,2,\ldots$. The first three points are $5/6$, $3/4$ and $7/10$. All are in the convergence strip. The limit is the removed pole. An entire $H$ only needs to agree with $V_K$ at points arbitrarily close to **one** finite accumulation point, excluding that point itself. Each candidate may use a different set. This is `Fits`. The values in this test are exact.

## Why the measurements determine a function

Let $f_K$ be an entire continuation of $(z-1)\zeta_K(z)$. The [root-sum theorem](../../../../../../../../lean-ideal73/SuperZeta/UnitSpectrum.lean#L40) and the formula for the rational ideal count give

$$
\frac{R(s)}{I_{\mathbb Q}(s)}=A(s)=2\pi^{-2s}(2^{2s}-1).
$$

Division is legitimate because $\Re(2s)>1$. Therefore the entire function

$$
H_K(s)= A(s)^{d_K} f_K(2s)
$$

agrees with the measurements throughout the strip. This proves existence. For uniqueness subtract this model from any entire candidate. The difference vanishes at points accumulating in the complex plane. The analytic identity theorem makes it identically zero. This argument compares each candidate to the model separately, so their sets of sample points need never overlap. [FieldTarget.Series.identify](SeriesData.lean) makes this step explicit. The definition of `selected` chooses the unique function using only `Fits`.

At $s=1/2$ the selected function is nonzero. For $\Re s>0$, $A$ cannot vanish. Hence $H_K(s)=0$ exactly when $f_K(2s)=0$. This proves a pair of implications. The assertion that every such zero has real part $1/4$ implies the all-field statement in the usual coordinate. The converse follows by uniqueness of the pole-removed field continuation. See [FieldTarget.Series.equivalence](SeriesTower.lean). The forward proof below establishes the quarter-line assertion without calling an earlier ERH theorem.

## Follow the samples to the prime inequality

1. **Recover orders.** [SeriesData](SeriesData.lean) divides the selected function by $2s-1$ to restore the pole. For a relative extension of degree $t$, [SeriesChannel](SeriesChannel.lean) forms the quotient of the top reading by the $t$-th power of the base reading. Powers of $A$ cancel. Read the order of the quotient, including at simultaneous zeros. For the two turns over the degree-eight base, the order is divided by 48 and the pole gives $2/48$.
2. **Force excess.** A putative zero above a cleared base gives a nonzero residue. [The prime-series transformation](../rooted/RootedChannel.lean) carries $P(z)$ to $2P(2s)$ with the same residues. The cleared base contributes order zero, and the upper field contributes nonnegative order on the real segment. A Gaussian selection and a polynomial direction test force a failing scale at each sufficiently late power. The base case uses rational real nonvanishing.
3. **Bound the same quantity.** [The matrix obstruction](../rooted/README.md#what-cannot-be-bought) tests cylinder products against a list of rectangular integer products with a common dyadic denominator. OpenAI's host and two cuts preclude a cheap approximation. The resulting plane price, compatible reduction, mirror and digit estimates supply a witness. A schedule paying for the excess would contradict the cost of that witness. This gives control for every direction on every scale at arbitrarily late powers.
4. **Meet and descend.** [SeriesTower](SeriesTower.lean) intersects those powers with the tail forced by the zero. Over the degree-24 field it uses a fixed turn, a painted determinant and two certified grid moments. The rational start, the degree-eight base, the degree-24 turn and the lift to Galois overfields give the statement for any number field by descent. Nonvanishing on and to the right of $\Re z=1$ covers the remaining region.

The [full argument guide](../ARGUMENTS.md) details each reused comparison. The root samples recover the common normalization. The field ideal sums, analytic continuation, prime selection and tensor estimates have separate jobs. This construction supplies no list of new Dottie roots attached to an arbitrary field.

## How to inspect the proof

The [theorem trace](evidence/report.json) follows 145 paths. In particular its theorem-body edges contain this path.

```text
Series.supplied_erh
  Series.supplied_line
    Series.line
      Series.identify
        Series.on_strip
          Series.calibrate
            SuperZeta.UnitSpectrum.root_hasSum
```

Further edges lead to `RootBounds.indexed_stieltjes` and `Ray.root_series_reconstruction`. The matrix path goes through `Series.matrix_obstruction`, `RootedPrice.local_rule`, `CylinderWire.crossing_eq`, `CylinderWire.read_word` and the row Gram identity. The proof contains neither `Rooted.supplied_erh` nor `AxisPhase.supplied_erh`. The count of OpenAI modules contributing declarations is unchanged at 760 of 798 imports.

[Four module replays and 37 axiom reports](evidence/build.json) cover the new Lean files. The [full replay](evidence/replay.log) starts in an empty environment at trust zero, checks a closure of 164,516 declarations across 5,477 modules and returns `BODY_EQUAL` for the exact target. The [object receipt](evidence/replay.json) connects it to the 928 staged objects in that closure. The [source manifest](evidence/manifest.json) describes the 980-module build. The [build instructions](../../../../README.md) give the pinned suppliers, including the Super Zeta library. Run the last command with that environment and a fresh output directory.

```sh
python -B -X utf8 verify_series.py
python -B -X utf8 verify_series.py --path SuperZeta.UnitSpectrum.root_hasSum
python -B -X utf8 verify_series.py --upstream /path/to/math/lean --prepare /path/to/new-directory --build
```

The proof uses [OpenAI math](https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1) under [Apache 2.0](../../../../../UPSTREAM-LICENSE). It adapts the argument to the measurements above and keeps the cited tensor, arithmetic and analytic inputs.
