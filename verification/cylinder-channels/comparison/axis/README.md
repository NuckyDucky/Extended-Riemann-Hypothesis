# The prime cylinder from a mean and a price

[AxisCylinder.supplied_erh](source/AxisCylinder.lean) proves the following statement with no extra hypotheses. For every number field $F$ there exists an entire $Z$ such that

$$
\begin{aligned}
Z(s)&=(s-1)\zeta_F(s) &&(\Re s>1),\\
Z(s)=0,\quad\Re s>0 &\ \Longrightarrow\ \Re s=1/2.
\end{aligned}
$$

The declaration `explicit_statement` spells out all the quantifiers. [AxisPaths.lean](AxisPaths.lean) also checks the equality of the two statements by `rfl`. The [selected replay](evidence/selected-replay.log) and [stock replay](evidence/replay.log) concern the same root, `FieldTarget.PrimePairs.AxisCylinder.supplied_erh`.

## Follow a zero to the contradiction

The whole assembly is `AxisRoute.conclusion AxisSignal.signal control`. [AxisRoute](source/AxisRoute.lean) specifies the two inputs before either is supplied. A signal forces an excess on arbitrarily large scales. Control gives one auxiliary prime for which all sufficiently large scales pass a strict bound. Evaluating the signal at that prime puts both conclusions on the same scale.

### 1. Take one mean over the relative layer

For an embedding $i:k\to K$ with $K/\mathbb Q$ Galois, let $\Gamma$ consist of the nonidentity automorphisms fixing the image of $k$. Write $d_K=[K:\mathbb Q]$. For the Frobenius readings $w_g$, [AxisLayer.analytic](source/AxisLayer.lean) gives the mean and its residue function

$$
w(p)=\frac1{|\Gamma|}\sum_{g\in\Gamma}w_g(p),\qquad
r(z)=\frac1{|\Gamma|}\left(\frac{\mathrm{ord}_z\zeta_K}{d_K}
                          -\frac{\mathrm{ord}_z\zeta_k}{d_k}\right).
$$

A nonzero difference of normalized orders forces the layer to be nonempty. If the lower field is already clear to the right of the critical line, a zero of the upper field there gives a nonzero mean residue. This uses two field zetas through [OrbitAnalyticTurn.layer](../source/OrbitAnalyticTurn.lean). The general lift does not require separate analytic continuation for every direction.

### 2. Recover a single direction

[AxisMean.select](source/AxisMean.lean) applies the analytic argument to that mean. [AxisGaussian.pass](source/AxisGaussianPass.lean) uses a common finite set of primes and one polynomial per direction. [AxisColor.pick](source/AxisColorPick.lean) chooses a frequent winner at left endpoints. Each of its failed closed intervals spends a distinct root of that same polynomial. [AxisColor.pack](source/AxisColor.lean) obtains one direction positive on the retained intervals.

[AxisSignal.simultaneous](source/AxisSignal.lean) and [OrbitAny](../source/OrbitAny.lean) give an excess after rounding. For each $q>1$ a single direction works on a cofinal subsequence. In particular, given **any** lower cutoff on the base, a qualifying scale exists beyond it. This is the precise sense of arbitrarily late windows here. There is no required spacing between successive good scales.

The physical exponent $J$ can equal zero. For $b=t^A$ and $E=A(J+50)-50$ one has $X(b,b^J)=X(t,t^E)$ with $X(b,m)=m^2b^{100}$. A finite prefix of physical labels can share the center. In this proof $E\ge100000$ and the regular window and the rounding threshold are evaluated on the auxiliary scale. [The exponent guide](../Exponents.md) distinguishes the two readings.

### 3. Rule out recurrent excess using the price

[AxisPrice.individual](source/AxisPricePatch.lean) gives a finite inequality. Write $N>0$ for the number of finite places, $W$ for the width, $a_v$ for a local rate, $w_v$ for its place weight, and $f$ for the binary fee. Under the local approximation hypotheses and $n\delta>W\log N$, the theorem gives

$$
0\le (n\delta-W\log N)\left(\mathrm{arch}(T)+\sum_v w_va_v\right)
      +2 f\sum_v w_v\max(0,-a_v).
$$

Only negative finite rates enter the error. The argument passes through a [uniform radius](source/AxisPriceRadius.lean), a [recursive cutoff](source/AxisPriceCut.lean) and an [integer relay](source/AxisPriceRelay.lean). [AxisPrice.at_embedding](source/AxisPriceFinite.lean) uses the resulting inequality and the upstream descent to supply a product formula at an embedding.

[AxisBarrier.supply](source/AxisBarrier.lean) converts this into a lower bound. A history covering the prescribed period costs **strictly more than one** above its starting cost. [AxisInterior.revisit](source/AxisInterior.lean) retains the original prime set throughout a shifted window. Consequently a persistent positive excess would pay for $m^3$ separated windows with gain $8\log m$ each. The split-prime estimate pays for the next $m^3$ steps that complete the cover. Each group costs at most

$$
m^3\cdot 9\exp(-4\log m)=9/m.
$$

For $m\ge18$ the total increase is at most one. The incompatible inequalities on that very history are [AxisGrowth.impossible](source/AxisRecurring.lean). The proof supplies the growth and mesh conditions as well as this cost calculation.

It follows that for every fixed $\varepsilon>0$ and all sufficiently small positive $x$, every direction has core weight below $\log q/d_K+\varepsilon$. [AxisControl.recover](source/AxisControl.lean) subtracts the other directions from the measured total. With gap $1/m^3$ and $\varepsilon=(1/m-1/m^3)/d_K$ it recovers the lower bound $\log q/d_K-1/m$. This feeds [prevent_regular](source/AxisRecurring.lean) and [AxisControl.raw](source/AxisControl.lean). The trace excludes the old all-direction Chebotarev step.

### 4. Read the determinant and return to all fields

The field sequence in [AxisRoute](source/AxisRoute.lean) runs from $\mathbb Q$ to the degree-eight base, to the degree-24 cylinder, to Galois overfields containing the cylinder and finally down to the given number field. On the cylinder one can fix either turn in advance. With a clear base, a zero of multiplicity $h$ in the open right half of the critical strip gives that turn a residue of $h/48$.

[The signed two-by-two test](../source/CylinderERH.lean) identifies an excess with failure of the strict log determinant test everywhere in the band. Equality at the threshold still fails. For the other lifts, [exact_scale_pass](../source/DeterminantScale.lean) compares determinant height with the core weight at a common positive precision. These identities transfer a bound. The inequality in step 3 supplies its force.

The [theorem paths](evidence/selected-values.json) show the twelve-class row identity in the density calculation. They also show Super Zeta observations entering `AxisRoute.cylinder`. This invocation uses the neutral reader with zero perturbation. The Dottie grid and exterior checks in `AxisRoute.checks` follow from the order result. A finite numerical scan is never used to infer the infinite statement.

## What Lean used

The later [AxisSigned](collision/README.md) proof uses the selected sources below as its starting point. It retains [OpenAI math](https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1) for substantial parts of the argument and gives an exact [failure criterion](collision/source/AxisSigned.lean#L41) for the sparse tests and checks the resulting all-field theorem in a [separate replay](collision/evidence/replay.log).

| Build | OAI modules imported | OAI modules in proof | OAI names in proof | All modules in proof | All declarations in proof |
|---|---:|---:|---:|---:|---:|
| [FocusedCylinder](../positive/README.md) | 1,003 | 914 | 21,049 | 5,598 | 167,132 |
| [AxisCylinder stock](evidence/report.json) | 1,009 | 841 | 19,445 | 5,525 | 165,163 |
| [AxisCylinder selected](evidence/selected-report.json) | 874 | 840 | 19,445 | 5,523 | 165,163 |

The stock sources are the project's existing Lean 4.35 port and the new cylinder files. The selected build makes the [recorded selections](evidence/sources.json) in 19 project files and one upstream file. The selected [AngularWidth](source/AngularWidth.lean) retains the upstream translation result and omits unrelated spherical integration. The selection changes imports and can change inferred instances. Each build gets a separate replay.

Relative to FocusedCylinder, the selected proof drops **74 whole OpenAI modules** and the selected build imports **129 fewer**. Neither comparison adds an OpenAI module. In particular, the extra change from the stock to the selected proof removes `Torsion.ZHat` from the closure. The number of reachable names stays the same at this step.

The proof count is the union of defining modules in the transitive kernel closure. The import count includes modules loaded even if no name from them is reachable. Both upstream columns use the `OAI.` module prefix. Neither count measures authorship. The [stock](evidence/values.json) and [selected](evidence/selected-values.json) paths trace references in theorem values alone. They establish use in these proofs. Logical necessity would require a different argument.

The [index](evidence/atlas.json) partitions the 840 remaining OpenAI modules by where they enter the proof. Of these, 569 occur exclusively under `AxisControl.control`, 145 exclusively under `AxisPrice.at_embedding`, nine exclusively under `AxisSignal.signal` and one exclusively under `AxisRoute.conclusion`. Another 116 have multiple paths through these groups. Here “exclusively” describes the current graph, including references in types. Supplying a new proof of a theorem can still require some of the same modules.

The checked proof uses substantial [OpenAI mathematics at the pinned revision](https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1) under [Apache 2.0](../UPSTREAM-LICENSE). Remaining inputs include Hecke continuation and residues, principal digit primes, Gaussian analysis, activation, resonance, fan splitting, tensor laws and compactness descent. Five `Arith.CFT` modules still occur. The path through `Hecke.mem_ann` reaches digit primes, while `Hecke.euler_one` enters via zeta residues. The project sources credit adapted parts individually.

## Inspect or replay

From this directory, Python 3.11 or later can check the recorded evidence and display a witness path to any retained OpenAI module.

```sh
python -B -X utf8 verify.py
python -B -X utf8 atlas.py --parts
python -B -X utf8 atlas.py --list
python -B -X utf8 atlas.py --path Arith.CFT.Dual
```

[atlas.py](atlas.py) prefers a chain of theorem values. A line marked `kernel` follows a more general constant reference, which can enter through a type or definition. The index records one witness per module. Use [the report](evidence/selected-report.json) for the full lists of modules added or removed from the previous root and all named exclusions.

For a new build, use the pinned OpenAI `lean/` tree, the Lean 4.35.0 toolchain in [the manifest](evidence/sources.json), and the project and Mathlib suppliers listed there on `LEAN_PATH`. Start with an unused output directory. Omit `--selected` to rebuild the stock graph in a second directory.

```sh
python -B -X utf8 verify.py --upstream /path/to/math/lean --selected --prepare /path/to/work --build --fresh
```

The default check validates the records. The rebuild compiles sources, invokes [Fresh.lean](../audit/Fresh.lean) in a trust-zero environment, exports the graph, and compares the sorted set of reachable declaration and module pairs with the recorded digest. The three reported axioms are `propext`, `Classical.choice` and `Quot.sound`. There is no `sorryAx`. The result uses general Lean proofs, including arguments about infinite sets and limits.
