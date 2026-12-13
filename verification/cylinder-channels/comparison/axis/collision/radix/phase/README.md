# A finite phase test for integer masks

[The generated AxisPhaseERH module](verify_phase.py#L53) proves `FieldTarget.AxisPhase.supplied_erh`. The proof uses the cylinder's signed criterion. Its new calculation selects a single vector of residues using a finite sum of nonnegative weights. It supplies the approximation that enters the four-site argument in the [integer mask proof](../square/README.md).

[From a zero to a contradiction, twice](ARGUMENTS.md) walks through the original comparison and the Super Zeta and prime cylinder route, with the formulas and source links for both.

## Find one good sample

Take a finite nonempty set of samples $c$ and $N$ real phases $t_i(c)$, read modulo one. Write $e(t)=\exp(2\pi i t)$. Assume

$$
\Re \sum_c e\left(\sum_i k_i t_i(c)\right)\ge 0
\quad\text{whenever}\quad k_i\in\mathbb Z,\quad |k_i|\le 3m .
$$

[AxisFejer](AxisFejer.lean) uses $K_m(t)=|\sum_{a<m} e(at)|^2$. Give each sample weight $\prod_i K_m(t_i) K_{2m}(t_i)$. The two lengths play different roles.

* Fix one coordinate and expand both squares there. For each pair $a,b<m$ in the first square, retain the pairs $u+b,v+a$ with $u,v<m$ in the second. The surviving frequency is $u-v$. The omitted terms have nonnegative sums after expansion of the other coordinates. This bounds total weight below by $m^2$ times the total after dropping $K_{2m}$ in this coordinate.
* The geometric sum gives $|e(t)-1|^2 K_{2m}(t)\le 4$. Summing the coordinate inequalities and taking a weighted average gives one sample with $m^2\sum_i |e(t_i)-1|^2\le 4N$.

The inequality $4|t-\mathrm{round}(t)|\le |e(t)-1|$ now gives simultaneous error at most $R$ when $N\le (2mR)^2$. The nonzero total weight follows by keeping the constant frequency. All sums are finite.

## Apply the test to a square

For an integer target $Y$ and columns $W_j$ bounded in absolute value by $B$, choose each $c_j$ in $\{0,\ldots,QD-1\}$. [AxisResidue](AxisResidue.lean) uses the phases

$$
t_i(c)=\frac{D Y_i-\sum_j c_j W_{ji}}{QD}.
$$

If a frequency pairs nontrivially with a column, the complete sum over that column vanishes since $3mNB<QD$. If it pairs trivially with every column, the short integer test on the dictionary forces its pairing with $Y$ to vanish. Thus each sum of characters is either zero or the sample count. This argument uses complex roots of unity to select integer residues.

For $w\ge 1$ take $N=2^{4w}$, $B=2^{2w}$, $Q=2^{Aw}$, $D=2^{(A+9)w}$ and $m=2^{(2A+2)w-1}$. With $R=Q^{-2}$ we obtain, for every entry simultaneously,

$$
\left|Y_i-D^{-1}\sum_j c_j W_{ji}-Qz_i\right|\le Q^{-1},
\qquad 0\le c_j<2^{(2A+9)w}.
$$

The short test now needs height $2^{(2A+3)w}$ in place of $2^{(2A+8)w}$. At $w=A=1$ this gives $m=8$, a test bound of $32$ and a coefficient alphabet of size $2048$. The previous bounds were $1024$ and $131072$.

## What the proof uses

[The replay](evidence/replay.log) records a trust-zero check from an empty environment. It returns `BODY_EQUAL` for the all-field statement with `propext`, `Classical.choice` and `Quot.sound`. [The trace](evidence/report.json) reaches 163,444 declarations, including 17,931 from 760 OpenAI modules. The preceding proof reached 763 and imported 804. This one imports 798. [Ten module checks](evidence/build.json) and the [object record](evidence/replay.json) cover the changed build and its inputs.

The diagonal obstruction, plane prices, mirror and digit constructions still use [OpenAI math](https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1) under [Apache 2.0](../../../../UPSTREAM-LICENSE). The [source index](roles.md) groups the 255 modules reached exclusively through `AxisCollision.wins` in this proof. The count describes this trace and gives no estimate of the work needed to replace them.

Run these commands here. The last one requires the [pinned build inputs](../../../README.md).

```sh
python -B -X utf8 verify_phase.py
python -B -X utf8 verify_phase.py --path AxisFejer.gain
python -B -X utf8 verify_phase.py --upstream /path/to/math/lean --prepare /path/to/work --build
```
