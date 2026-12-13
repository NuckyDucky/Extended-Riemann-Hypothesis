# Every natural exponent at the prime center

[The all-field theorem](source/CylinderAny.lean) has type `ExtendedRiemannHypothesis.Statement`. For every number field $F$, it supplies an entire function agreeing with $(s-1)\zeta_F(s)$ on $\Re s>1$. Every zero of that function with positive real part has real part $1/2$. [The selector](source/AnySelector.lean) works for every schedule $\sigma\colon\mathbb N\to\mathbb N$. The displayed proof chooses $\sigma(A)=0$ to exercise the endpoint.

## What changes when $J$ is small?

Write $X(b,m)=m^2b^{100}$. Choose $A\ge2$, $b=t^A$ and $E=A(J+50)-50$. The following identities preserve the prime center and give the precise excess threshold.

$$
X(b,b^J)=X(t,t^E),\qquad
\frac{t}{t^E}=\frac{b/b^J}{t^{51(A-1)}}.
$$

Here $E>0$ even for $J=0$. The comparison uses the auxiliary scale's regular bands and the threshold on the left. At the physical exponent zero, `RegularH b 1 c` forces the empty band. An assertion that every point of that empty band has excess would convey no information. [The positive-scale proof](source/OrbitPositiveCap.lean) and [the endpoint calculation](../source/OrbitZeroField.lean) keep the two scales separate.

For example, choose $(A,J)=(1326,0),(1300,1),(1275,2)$. Each gives $E=66250$, so the three readings test the same center $t^{132600}$ at threshold $t^{-66249}$ on the same bands. [OrbitExample.readings](../source/OrbitExample.lean) proves the equivalence. [OrbitTogether](../source/OrbitTogether.lean) synchronizes arbitrarily long finite lists with a common direction. The [sampling proof](../source/OrbitAny.lean) works for every fixed natural exponent. A single large-base cutoff for arbitrary window subsets also works whenever $(2000J)^2\le b$. See [the exponent guide](../Exponents.md) for the quantifiers.

## Where the comparison enters

A proposed pole produces a common signal. [OrbitFieldPowers.frequent](source/OrbitFieldPowers.lean) transfers it into arbitrarily late excesses. The relative field argument uses the twelve-class matrix, the signed determinant and the Super Zeta observations. [CylinderComparison.no_excess](source/CylinderComparison.lean) pairs a positive digit gain with an arbitrarily small upper bound under excess. It suffices to exceed one quarter of the positive rate. This step still uses substantial digit, tensor, price and analytic results from [OpenAI math](https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1), under the [Apache 2.0 license](../UPSTREAM-LICENSE).

[The dependency trace](evidence/dependencies.json) checks both required and excluded declarations. [The comparison](evidence/counts.json) counts names paired with defining modules. Of the 167,349 reachable declarations, 21,279 are in 925 `OAI.` modules. Relative to `CylinderSquares`, 152 such pairs disappear and one generated equation appears. These counts measure reuse by name and module. They do not measure originality or compare proof bodies. [compare.py](compare.py) describes the three closure files required to regenerate the counts.

## Reproduce the checks

This directory is a separate Lean environment. It preserves the pinned original tree and the earlier comparison. [Scale.lean](source/Scale.lean) changes the hypothesis `J_large` from $100000\le J$ to $1\le J$. The [source manifest](evidence/sources.json) describes the complete graph and identifies the other overlays. Never combine a stock and a modified `Scale.olean` in one proof.

The recorded run used Lean 4.35.0. It rebuilt all 110 affected sources, comprising 44 upstream and 66 project modules, and reused unchanged compiled dependencies. There are 324 project axiom reports in [the build record](evidence/build.json). [The replay log](evidence/replay.log) and [receipt](evidence/replay.json) record a fresh trust-zero replay with 167,349 reachable declarations from 5,601 modules, `BODY_EQUAL` and only `propext`, `Classical.choice` and `Quot.sound`. The final environment size also includes kernel-generated declarations.

From this directory, the first command checks stored evidence offline. The second checks all 1,156 source inputs against the pinned OpenAI `lean/` directory and the repository's 4.35 port recipe, and materializes a new source tree. Use a new destination on each run.

```sh
python -B -X utf8 verify.py
python -B -X utf8 verify.py --upstream /path/to/math/lean --prepare /path/to/new-tree
```

For a full source rebuild, first provide Mathlib, the 18 additional direct suppliers listed in the manifest and their transitive imports on `LEAN_PATH`. Append `--build --fresh` to the second command to recompile every input, trace dependencies and replay from an empty environment. The default evidence check performs no Lean compilation.
