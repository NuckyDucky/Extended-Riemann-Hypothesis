# One signed cylinder test for all number fields

[FieldTarget.AxisSigned.supplied_erh](source/AxisSigned.lean) proves [the all-field statement](../AxisPaths.lean) with no extra hypotheses. For each number field $F$ it supplies an entire $Z$ that equals $(s-1)\zeta_F(s)$ for $\Re s>1$. Every zero of $Z$ with $\Re s>0$ has $\Re s=1/2$.

The proof separates two jobs. **A zero forces a failing test. A signed digit construction supplies a successful test under the same conditions.** The two sides meet in [AxisBudget.Tests](source/AxisBudget.lean). The [kernel replay](evidence/replay.log) checks the assembled theorem.

A [second version](radix/README.md) packs both coordinates into a single residue and reduces the log-width allowance for the carry. It reaches 834 OpenAI modules in its proof and imports 868. Its sources, trace and replay are separate from the original signed build below.

## The exact test

Fix a Galois number field $K$ and a digit prime $Q$ with underlying prime $q$. Read the quantifiers in order.

1. Choose any auxiliary exponent $J\ge100000$.
2. For arbitrarily large natural numbers $d$, put $c=1/(d+1)$. For each such $d$ there must be one integer budget $C\ge0$.
3. At arbitrarily large $k$, set $b=q^k$ and $m=b^J$. **Every** core $U$ realizable at this base must have a covering scale $s$ at the same base. Its core contains $U$.
4. The covering scale can use its own regular dilation band and any budget $D\le C$. It must satisfy [Hit](source/AxisCollision.lean). This asks for compatible prices at an embedding and a reduction, a product formula, and a finite admissible array whose gain strictly exceeds the price ceiling.

“Arbitrarily large” means that for every proposed cutoff there is a qualifying index at or above it. The successful powers may depend on $d$. The budget $C$ works across those powers and cores. The embedding, prices and array may depend on the individual test.

[AxisBudget.transport](source/AxisBudget.lean) restricts the tags to the smaller core, weakens the height and low bounds, and compares the two ceilings. It uses equal $b,m$, an increase of $c$, and an increase of the budget. The two dilation bands can be unrelated. This is why one covering scale per realizable core suffices. Then `promote` gives a test on every scale at the successful powers for any allowed positive band parameter.

## How the contradiction works

[AxisSparse.simultaneous](source/AxisSparse.lean) turns a nonzero residue of the mean into an excess on **some** scale at **every sufficiently late power**. It uses the two field zetas in [AxisLayer](../source/AxisLayer.lean) and polynomial selection in [AxisMean](../source/AxisMean.lean). The physical exponent can be zero under the [rescaling identity](../../Exponents.md). The lower bound on the auxiliary exponent remains in force.

[AxisCollision.uniform](source/AxisCollision.lean) chooses the period bound and threshold before the price and embedding. A successful test then forces every covering history to exceed its initial cost by more than one. [AxisCofinal](source/AxisCofinal.lean) applies this at the successful powers. In the recurrent case the [two groups of windows](../source/AxisRecurring.lean) would cost at most $18/m\le1$ for $m\ge18$. The resulting upper bound, the measured total and the split-prime estimate give control in every direction. At **arbitrarily late powers**, **all** regular scales there pass. The lemma `meet` evaluates excess and control on the very same scale.

[AxisSparse.checks](source/AxisSparse.lean) applies the [signed determinant identity](../../source/CylinderERH.lean) on the degree-24 cylinder. Fix either turn over the degree-eight base. With the base clear, an upper-field zero of multiplicity $h$ gives that turn residue $h/48$. The field argument runs from the rationals through the base and cylinder to Galois overfields, then descends to the requested field. The trace also reaches the twelve-class row identity, the neutral Super Zeta reader and the Dottie grid and exterior checks. The order argument supplies those checks.

In [AxisSigned](source/AxisSigned.lean), `sufficient` turns the test criterion into the all-field statement. The theorem `losing_iff` identifies failure for one digit prime exactly. One $J$ defeats every sufficiently large $d$. For every budget, every sufficiently late power then has a realizable core with no successful cover at that budget or below. The theorem `field_of_failure` shows that failure of the all-field statement would give **one Galois field** where this happens for every digit prime. The theorem `provided` supplies a successful prime in that very field.

## How the construction passes the test

The construction of `provided` currently proves the stronger `AxisCollision.Adaptive` condition. [AxisCollision.wins](source/AxisCollision.lean) takes a digit prime, an [embedding price](../source/AxisPriceFinite.lean) and a compatible reduction. The [digit circuits](source/AxisResonance.lean) produce blocks from which [OrbitContext](../../source/OrbitContext.lean) realizes finite arrays. The resulting gain is at least the ceiling plus one. Then `AxisBudget.of_full` supplies the sparse tests above.

Here is the scalar step used inside the digit circuits. For a bit $x$ and $0\le g<L$ store the two symbols $g$ and $t=g+1-x$. The second alphabet has size $L+1$. The [integer decoder](source/AxisReflectionScalar.lean) is exact,

$$
g+(1-t)=x.
$$

For $L=5$ and $g=4$, the tags are $5$ and $4$ for bits $0$ and $1$ respectively. The extra symbol keeps the endpoint. With $R$ the real geometric scale, [AxisReflection.binary](source/AxisReflectionLift.lean) uses $L=\lceil R^{400}\rceil$. For sufficiently large $R$ the charge per slot is at most $R^{-175}$, and there are at most $R^{15}$ slots. The sum is at most $R^{-160}$. [AxisReflection.splitting](source/AxisReflection.lean) and [AxisResonance.pulse](source/AxisResonance.lean) use this estimate in the fan and pulse steps.

## How much of the upstream proof remains?

| Root | OpenAI modules imported | OpenAI modules reached | OpenAI declarations reached | All declarations reached |
|---|---:|---:|---:|---:|
| [FocusedCylinder](../../positive/README.md) | 1,003 | 914 | 21,049 | 167,132 |
| [AxisCylinder selected](../evidence/selected-report.json) | 874 | 840 | 19,445 | 165,163 |
| [AxisSigned](evidence/report.json) | 870 | 836 | 19,403 | 165,134 |

Both lists for `AxisSigned` are subsets of the corresponding `FocusedCylinder` lists. The signed step removes four further modules from both lists relative to the selected proof. These are `Reflection.Fan.Pad`, `Reflection.Fan.Binary`, `Reflection.Fan.Theorem` and `Resonance.Pulse`. [The manifest](evidence/manifest.json) records the source changes, including the reduced imports in `OrbitContext` and the retained portions of `AxisBarrier` and `AxisControl`.

Of the 836 modules, **72** occur only in `sufficient`, **495** only in `provided` and **269** in both. Within those 495, the trace records every direct reference from `AxisCollision.wins` that can reach each module.

| Entry through `wins` | Construction-only modules reached exclusively through that entry |
|---|---:|
| `AxisResonance.digit` | 239 |
| `AxisPrice.at_embedding` | 145 |
| `OrbitContext.from_circuits` | 20 |
| `hasDigitPrimes` | 6 |
| More than one entry | 85 |

An entry count describes the current dependency graph. Any replacement must be traced again to measure its actual savings. A module can contribute through a type or definition. The graph measures neither mathematical originality nor the effort required to replace a result.

The proof uses [OpenAI math at the pinned revision](https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1) under [Apache 2.0](../../UPSTREAM-LICENSE). Among the retained ingredients are Hecke residues, digit-prime existence, Gaussian analysis, tensor prices, wall geometry, fan composition, probes, propagation and activation. The source headers identify adaptations. This is a proof using substantial upstream results.

## Build just the implication

[The separate build](evidence/receiver.json) stops at `FieldTarget.AxisSigned.sufficient : Criterion → ExtendedRiemannHypothesis.Statement`. It leaves out `AxisCollision.wins`, `AxisSigned.provided` and the final theorem. It uses **355 OpenAI imports and 340 OpenAI proof modules**. Of the 495 modules specific to the construction, only `Price.View.Move` is imported here and none are reached by the implication.

All 148,375 reachable declaration names match the implication inside the complete proof. Exactly one name changes its defining module. Lean generates the equation `gain.eq_1` in `AxisCollision` when `DigitSum.Carry` is absent. This accounts for 340 versus 341. The checker saves both raw digests and checks that single change explicitly.

To substitute another construction, prepare this build in its own directory. Supply a proof of `FieldTarget.AxisSigned.Criterion`, then apply `FieldTarget.AxisSigned.sufficient` to it. For example, given a proof `h` in the current Lean context, the complete last step is

```lean
example (h : FieldTarget.AxisSigned.Criterion) :
    ExtendedRiemannHypothesis.Statement :=
  FieldTarget.AxisSigned.sufficient h
```

The working [closed proof](source/AxisSigned.lean) supplies this input through `provided` and uses the equivalent failure formulation. The isolated build is conditional and has its own four module replays. The trust-zero replay below covers the full proof.

## Verify and follow a path

From this directory with Python 3.11 or later, run

```sh
python -B -X utf8 check.py
python -B -X utf8 check.py --path AxisReflection.decode
python -B -X utf8 check.py --path Arith.CFT.Dual
```

The default run checks the saved [build records](evidence/build.json), [trace](evidence/report.json) and [replay receipt](evidence/replay.json). The trace contains 43 named theorem paths and an index for all 836 OpenAI modules. A `value` edge follows a theorem body. A `kernel` edge follows a general declaration reference. For a construction-only module the output also lists all direct entries through `wins`.

For a new replay use the [parent build prerequisites](../README.md), a pinned upstream `lean/` tree, Lean 4.35.0, the listed suppliers on `LEAN_PATH` and a new output directory.

```sh
python -B -X utf8 check.py --upstream /path/to/math/lean --prepare /path/to/work --build
```

Omitting `--build` prepares the sources only. Add `--receiver` and use a different output directory to prepare or compile and trace the implication alone. The full build traces the root and compares reachable name and module pairs. [Fresh.lean](../../audit/Fresh.lean) replays the closure from an empty kernel at trust level zero and checks the target and proof body. The replay count is three less than the closure count because the kernel generates three quotient declarations together. The reported axioms are `propext`, `Classical.choice` and `Quot.sound`. There is no `sorryAx`.
