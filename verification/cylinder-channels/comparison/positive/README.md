# Every natural exponent at the prime center

[The original positive-scale theorem](source/CylinderAny.lean) has type `ExtendedRiemannHypothesis.Statement`. For every number field $F$, it supplies an entire function agreeing with $(s-1)\zeta_F(s)$ on $\Re s>1$. Every zero of that function with positive real part has real part $1/2$. [The selector](source/AnySelector.lean) works for every schedule $\sigma\colon\mathbb N\to\mathbb N$. The first assembly chooses $\sigma(A)=0$ to exercise the endpoint.

## What changes when $J$ is small?

Write $X(b,m)=m^2b^{100}$. Choose $A\ge2$, $b=t^A$ and $E=A(J+50)-50$. The following identities preserve the prime center and give the precise excess threshold.

$$
X(b,b^J)=X(t,t^E),\qquad
\frac{t}{t^E}=\frac{b/b^J}{t^{51(A-1)}}.
$$

Here $E>0$ even for $J=0$. The comparison uses the auxiliary scale's regular bands and the threshold on the left. At the physical exponent zero, `RegularH b 1 c` forces the empty band. An assertion that every point of that empty band has excess would convey no information. [The positive-scale proof](source/OrbitPositiveCap.lean) and [the endpoint calculation](../source/OrbitZeroField.lean) keep the two scales separate.

For example, choose $(A,J)=(1326,0),(1300,1),(1275,2)$. Each gives $E=66250$, so the three readings test the same center $t^{132600}$ at threshold $t^{-66249}$ on the same bands. [OrbitExample.readings](../source/OrbitExample.lean) proves the equivalence. [OrbitTogether](../source/OrbitTogether.lean) synchronizes arbitrarily long finite lists with a common direction. The [sampling proof](../source/OrbitAny.lean) works for every fixed natural exponent. A single large-base cutoff for arbitrary window subsets also works whenever $(2000J)^2\le b$. See [the exponent guide](../Exponents.md) for the quantifiers.

## Four proofs of the same statement

All four roots have type `ExtendedRiemannHypothesis.Statement`. The table counts the kernel declarations reachable from each root and the modules defining them. Within each row, the last two columns count only names defined by modules beginning with `OAI.`.

| Root | Declarations | Modules | OAI declarations | OAI modules |
|---|---:|---:|---:|---:|
| [FocusedCylinder](source/FocusedCylinder.lean) | 167,132 | 5,598 | 21,049 | 914 |
| [GuardedCylinder](source/GuardedCylinder.lean) | 167,549 | 5,624 | 21,239 | 922 |
| [OrbitResidues](source/OrbitResidues.lean) | 130,783 | 4,169 | 21,239 | 922 |
| [CylinderAny](source/CylinderAny.lean) | 167,349 | 5,601 | 21,279 | 925 |

### The fixed-turn argument

[FocusedCylinder](source/FocusedCylinder.lean) fixes one turn before selecting a zero, point or scale. A simple upper-field zero in the right half of the strip would contribute exactly $1/48$ to that reading once the lower field is clear. [The calculation and input map](Inputs.md) show how this signal meets the signed determinant. The general field lifts use forward reciprocity. The product formula is obtained from a height condition and a tensor bound restricted to integer coefficients.

[The focused trace](evidence/focused.json) checks 55 required declarations, excludes 171 and uses the single-turn theorem as its positive control. [FocusedPaths.lean](FocusedPaths.lean) compares the imported target with the explicit all-field formula by definitional equality and checks 13 direct chains in the proof bodies. [Its output](evidence/focused-values.json) includes the paths to the retained height and Hecke results. [The comparison](evidence/focused-counts.json) drops 230 upstream declaration–module pairs relative to CylinderAny and adds none. The 40 pairs dropped by GuardedCylinder are included in those 230. This accounts for 190 further removals.

### The signed cylinder argument

Start with [GuardedCylinder](source/GuardedCylinder.lean). The implication works in two directions on the degree-24 field.

1. A zero on the wrong side of the line forces a nonzero residue in the relative layer. [The scheduled selector](source/AnySelector.lean) and [OrbitFieldPowers.frequent](source/OrbitFieldPowers.lean) transfer this to one direction with excess throughout the dilation band on arbitrarily late scales. For each lower cutoff, one can find another such scale beyond it.
2. [CylinderERH.reverse](../source/CylinderERH.lean) identifies this excess with failure of the signed determinant test at **every** dilation in the band. The converse is part of the same equivalence.
3. [OrbitGuard.cylinder](../source/OrbitGuard.lean) gives a passing dilation on every sufficiently late scale, using the new price ceiling, the twelve-class decoder and the Super Zeta observations. The pass holds for all choices of painting at that dilation. This contradicts the failure in step 2.
4. The disk argument uses two-moment certificates and a separate implication for the complementary region. The rational base uses the dyadic sign and the vanishing of the rational residues. [AnySelector.lift_of_exact](source/AnySelector.lean) applies the determinant comparison to each subsequent field lift.

The [dependency report](evidence/guarded.json) checks 50 required names and excludes 159. Its positive control marks `OrbitGuard.cylinder` as forbidden and verifies that the detector then finds the path to it. For nine specific chains, [ValuePaths.lean](ValuePaths.lean) checks every adjacent pair directly in the theorem bodies. [The Lean output](evidence/values.json) records the resulting paths, including the two paths to the imported height obstruction and Hecke residues. See [the gain calculation](../Gain.md) for the arithmetic argument underlying step 3.

### The residue argument

[OrbitAllPowers.no_pole](source/OrbitAllPowers.lean) uses the same comparison to force vanishing in every Frobenius direction. The rational sign condition comes from the dyadic argument on the real interval $(1/2,1)$. Summing the residues over the stabilizer of an embedded field gives its nonvanishing result. [OrbitResidues](source/OrbitResidues.lean) then applies it to the normal closure. This [shorter route](evidence/field.json) skips the cylinder decoding and the finite certificates.

[OrbitAllPowers.sharp](source/OrbitAllPowers.lean) also identifies when the calibrated test admits a common inhabited band. One prime works for every $A\ge2$, physical $J\ge0$ and $c>0$. With $E=A(J+50)-50$, the condition is exactly $c<1$ and $c^2 E<2$. The winning point may depend on the direction. [OrbitAt52](source/OrbitAt52.lean) works out a specific band and [OrbitTuned](source/OrbitTuned.lean) optimizes the gain over admissible regularities. These are further results. The ERH proofs do not depend on the two numerical examples.

### What changed relative to CylinderAny

[The original trace](evidence/dependencies.json) uses [CylinderComparison.no_excess](source/CylinderComparison.lean). GuardedCylinder and OrbitResidues replace its estimates, including eight named results for the clock, grid, width and extraction. Compare [the signed route](evidence/guarded-counts.json) and [the residue route](evidence/uniform-counts.json) with [the original positive scale](evidence/counts.json). Each drops the same 40 upstream name–module pairs and adds none. The signed route keeps the matrix and observations. [compare.py](compare.py) regenerates the comparisons from the corresponding closure files. The counts measure reuse by name and module. They do not compare proof bodies or measure originality.

The proofs use substantial results of [OpenAI math](https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1), under the [Apache 2.0 license](../UPSTREAM-LICENSE). Examples include the arithmetic tensor height obstruction, analytic continuation for Frobenius weights, fan splitting and resonance. In GuardedCylinder, `OrbitPrices.prices` calls `ColdPrice.exists_pf` and `PaintedTower.analytic` calls `Primes.frobAnalytic`. FocusedCylinder avoids both calls and still uses the underlying tensor height obstruction and Hecke residues.

## Reproduce the checks

This directory is a separate Lean environment. It preserves the pinned original tree and the earlier comparison. [Scale.lean](source/Scale.lean) changes the hypothesis `J_large` from $100000\le J$ to $1\le J$. The [source manifest](evidence/sources.json) describes the complete graph and identifies the other overlays. Never combine a stock and a modified `Scale.olean` in one proof.

The recorded run used Lean 4.35.0. It rebuilt all 148 affected sources, comprising 44 upstream and 104 project modules, and reused unchanged compiled dependencies. There are 491 project axiom reports in [the build record](evidence/build.json). [Thirteen module replays](evidence/modules.json) supplement four independent runs of Lean's kernel replay from an empty environment at trust level zero.

| Root | Replay evidence |
|---|---|
| FocusedCylinder | [log](evidence/focused-replay.log) and [receipt](evidence/focused-replay.json) |
| GuardedCylinder | [log](evidence/guarded-replay.log) and [receipt](evidence/guarded-replay.json) |
| OrbitResidues | [log](evidence/uniform-replay.log) and [receipt](evidence/uniform-replay.json) |
| CylinderAny | [log](evidence/replay.log) and [receipt](evidence/replay.json) |

Each run compares the original theorem's universe parameters, type and body with the replayed declaration. Each reports `BODY_EQUAL` and only `propext`, `Classical.choice` and `Quot.sound`. The final environment also contains kernel-generated declarations. These checks refer to the recorded executable and source versions.

From this directory, the first command checks stored evidence offline. The second checks all 1,202 source inputs against the pinned OpenAI `lean/` directory and the repository's 4.35 port recipe, and materializes a new source tree. Use a new destination on each run.

```sh
python -B -X utf8 verify.py
python -B -X utf8 verify.py --upstream /path/to/math/lean --prepare /path/to/new-tree
```

For a full source rebuild, first provide Mathlib, the 19 additional direct suppliers listed in the manifest and their transitive imports on `LEAN_PATH`. Append `--build --fresh` to the second command to recompile every input, trace dependencies and replay from an empty environment. The default evidence check performs no Lean compilation.
