# How much fresh information must the low signals carry?

Nick's ordered quaternion experiment, developed with Carl (OpenAI Codex). These are local Lean 4.37.0 comparison proofs for the splitting field of $X^3-X-1$. The [arithmetic suite](../README.md) has a separate Mathlib-only replay. **The independent positive margin remains open.**

See the [orientation and price map](../HiddenMap.md) for the exact single-output gain, successive readings, the binary limitation and a sufficient mirror comparison. The new supplement has 11 additional local Lean files including its audit driver. The independent arithmetic scope now includes 14 modules.

## What a positive witness must pay

In [Above](Margin.lean), $H$ denotes the restricted global price, $J$ the compatible residue price, $V$ the initial view, $L$ the low signals, and $n>0$ the number of original outputs. Write $H(V)$ and $J(V)$ for centered costs. The normalized gain is

$$g=(J(V_{\rm final})-H(V)-\mathop{\mathrm{charge}}\nolimits(L))/n.$$

[low_cost](BitStop.lean) proves a necessary inequality at **each** regular scale. For every enlargement $W\ge V$ whose center can reconstruct the integral signal of each low at its destination,

$$n g + \mathop{\mathrm{charge}}\nolimits(L)\le H(W)-H(V).$$

An enlargement can supply the initial conditions of the low tag tests directly. Adding the corresponding residue copies then costs nothing extra at the final view by convexity. Apply [no_low](NoLow.lean) with the enlarged initial view and the empty family. Taking $W=V$ proves [fresh_low](BitStop.lean). A positive witness must contain at least one integral low outside the centered closure of the initial information. A fresh low alone does not suffice. To get $g\ge\eta>0$ every such reconstruction must cost at least the charges plus $n\eta$.

[RecodePrice](RecodePrice.lean) proves that factoring through the existing readings and final-site information cannot increase total gain. At fixed output count a strict improvement requires a previously tied pair of labels to separate. Multiplication of each output by a fixed nonzero scalar leaves the gain unchanged. [TransferMargin](TransferMargin.lean) shows how to carry a fixed selected prime square on raw profitable witnesses for sufficiently large scales. This uses the existing resonance construction for raw prices. The square supplies zero additional gain. [BitPrice](BitPrice.lean) prices a fresh binary output at $\log(2)/100$ before checking admissibility. [bit_stop](BitStop.lean) proves this example inadmissible at every regular scale if OnePrice holds, for every nonzero multiplier.

## Why the empty family is ruled out

[ReverseBudget](ReverseBudget.lean) starts with $m^3$ final centers and sizes the two earlier stages backwards. For fixed $\varepsilon>0$ and inner radius $r>0$, set

$$a(n)=2+2\log(1+9n/\varepsilon),\quad b(n)=\lceil6a(n)/r\rceil,\quad R=2+a(b(b(m^3))).$$

The first stage uses an empty auxiliary band with height slack. The split-prime density suffices. [reserve_small](ReserveLimit.lean) proves $h+R\le cm$ eventually for any fixed real $h$ and $c>0$. [width_limit](WidthLimit.lean) proves that for fixed digit data, scale parameters and allowance index, eventually every admissible array with compatible prices and common log-width bound $h\ge0$ satisfying

$$h+R\le m\log(q)/6$$

has $g\le5\varepsilon$. This applies even with lows and uses no excess assumption. Empty low families allow the original array to be reused at arbitrarily large regular scales. [relocate](NoLow.lean) resets the spectra, and AxisCofinal.revisit supplies the later scales starting from the given regular one. A fixed positive gain contradicts the width bound. The transport argument has no corresponding license to discard arbitrary low tests.

## Exact remaining price hypothesis

[SinglePrice](SinglePrice.lean) isolates OnePrice, the existence of a cold price on one algebraically closed ambient field with ProductFormulaAt at one embedding of the sextic field. Every actual Above witness supplies it. Conversely for each digit datum with $q\ge10^6$ and scale parameters $P$, OnePrice gives a single $C$ such that for every real target $\eta$, eventually Above holds. This direction uses the existing OpenAI resonance machinery and residue reduction. [single_excludes](SinglePrice.lean) then excludes the specified BandExcess eventually. These filter statements alone do not assert existence of arbitrarily large regular scales for every parameter choice. No construction of OnePrice independent of the historical supplier is claimed here.

## Sources and verification boundary

The 35 supplemental source files were compiled locally with the shared 4.37 port. [Sources](Sources.tsv) lists LF-normalized published hashes and local warning counts. Eight warnings were in four earlier support files. [PriceWalk](PriceWalk.lean) traverses the dependencies of eleven results, with [counts and axiom reports](Audit.txt). Each walk found only propext, Classical.choice and Quot.sound. The local project-name lists were separately checked for absence of Recovery.matrix_obstruction, Recovery.control_of_matrix, Recovery.supplied_line, supplied_erh, AxisGrowth.prevent_regular and AxisPrice.at_embedding. This checks specific proof dependencies. The statements still quantify over prices, and the comparison uses upstream definitions and theorems.

The [external imports](Imports.txt) include the arithmetic files one level up, the local 4.37 OpenAI port and supporting modules such as AxisLayerDensity, AxisMirror, OrbitSchedule, RootedComparison and QuietTurn. Those local libraries are required to rebuild this supplement and are not bundled here. The [repository checker](../../../../lean437/check.py) excludes OAI imports from its independent scopes. GitHub Actions therefore checks the parent arithmetic modules only. The supplemental sources and local audit are provided for examination.

Adaptations of OpenAI's [math project](https://github.com/openai/math/tree/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/ExtendedRiemannHypothesis) use the [Apache 2.0 license](UPSTREAM-LICENSE.txt). The comparison specializes and changes its transfer, price and schedule arguments. See [Comparison/Gain](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Comparison/Gain.lean#L39), [Comparison/TagTest](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Comparison/TagTest.lean#L25), [Comparison/CoreTest](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Comparison/CoreTest.lean#L70), [Comparison/LowSignal](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Comparison/LowSignal.lean#L72), [Label/Convexity](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Label/Convexity.lean#L142), [Price/ProductFormula](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Price/ProductFormula.lean#L74), [Price/Residue](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Price/Residue.lean#L1), [Activation/Transfer/Defs](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Activation/Transfer/Defs.lean#L60), [Activation/High/Bridge](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Activation/High/Bridge.lean#L39) and [Activation/High/Propagate](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Activation/High/Propagate.lean#L85). The local resonance comparison also references the [earlier OpenAI revision](https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1).
