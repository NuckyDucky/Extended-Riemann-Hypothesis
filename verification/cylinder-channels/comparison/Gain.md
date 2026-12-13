# Working backward from the gain inequality

What would a replacement for the digit circuit construction have to do on the cylinder? The contradiction compares the same output under two prices. Only one block and one strict inequality are needed at a late scale. [OrbitGuard.sufficient](source/OrbitGuard.lean) gives this test its own Lean statement. [OrbitGuard.raw](source/OrbitGuard.lean) supplies it using digit circuits. The construction still draws on OpenAI's tensor theory, arithmetic prices, fan splitting, resonance pulse and analytic inputs.

## The quantity to beat

Let $d=[K:\mathbb Q]$, and let $c>0$ be the regularity parameter of the scale. Define

$$
T(d,c)=2+\left(\frac{64}{\min(1,c)}+\frac1{50}\right)
        \left(1+d(1+\log 3)\right).
$$

At the pair of prices selected in [OrbitPrices.prices](source/OrbitPrices.lean), an excess of primes in **any one** Frobenius direction forces the normalized gain of **every** admissible view below or equal to $T(d,c)$ at sufficiently late scales. Once the field and band regularity are fixed, the value of $T$ is independent of the chosen output width $C$, the number of lanes, the exponent and the direction. The point at which the estimate starts to hold may depend on the fixed scale parameters and $C$.

The lower construction can therefore choose $C$ after it sees $T$. For each sufficiently late scale, choose one block with $n>0$ lanes. The block must pass the low, output, width and routing conditions of [OrbitContext.Block](source/OrbitContext.lean). If $G$ denotes the difference of the two read centers minus the low charge, divided by $n$, the remaining requirement is

$$
G>T(d,c)+h,\qquad h=\log(\#\text{carry alphabet}).
$$

The read centers here use the **same** residue and the same three sets of share sites. [Block.realize](source/OrbitContext.lean) sends the carry alphabet once per lane. It recovers an admissible view of gain at least $G-h$. [Crosses](source/OrbitGuard.lean) allows a different positive gap above $T$ at each scale. Even a shrinking gap suffices. The existing supplier proves more by reaching every fixed margin.

## Why the ceiling is explicit

1. [OrbitLow.install](source/OrbitLow.lean) at precision exponent zero costs at most one unit per lane above the charge. [OrbitUnitHigh.extend](source/OrbitUnitHigh.lean) at tolerance one costs at most one more. Its site coordinate bound is $32/\min(1,c)$.
2. To account for width $w$, choose an integer $r>w$. Use the auxiliary split prime at size $M=rm$, so $M^2\le\log p\le2M^2$. The high extension allows this change through its polynomial upper bound. The extraction now needs a unit width coefficient at $M$. This is where $C$ disappears from the final price.
3. [OrbitCatalyst.fixed](source/OrbitCatalyst.lean) uses $M$ copies, an output alphabet $W$, and exactly $M\cdot\#W+1$ shared scalar values. If all scalar-output products have archimedean radius at most $R$, they take the box of radius $2R$ into the box of radius $3R$ by addition.
4. [OrbitResidueBox.count](source/OrbitResidueBox.lean) partitions the larger box by residue modulo $3\mathcal O_K$. In each class pick an origin $z_0$ in the box. The map $z\mapsto(z-z_0)/3$ is injective and has image in the smaller box. There are $3^d$ classes, so the enlargement costs at most $d\log 3$ in log cardinality. [OrbitReadout.fixed](source/OrbitReadout.lean) uses the larger common allowance $1+d(1+\log 3)$ for the two costs in the single-lane copy inequality. The imported copy inequality and the low-residue inequality remain in use.

## How the block is supplied

[OrbitFits.uniform](source/OrbitFits.lean) gives a common size cutoff for every scale with regularity at least a fixed positive constant. [OrbitOptimal.uniform](source/OrbitOptimal.lean) supplies the least admissible clock size $B=\lceil(\log m)^{\max(C,1)}\rceil$ at late scales, where $C$ here is the seed parameter of the clock.

The opening and closing times split the clock into three mandatory spans. If the spans have lengths $u_1,u_2,u_3$ and the maximum step is $\delta$, [OrbitGrid.optimal](source/OrbitGrid.lean) attains the minimum

$$
n_{\min}=\sum_{i=1}^3\left\lceil u_i/\delta\right\rceil,\qquad
16000mB\le n_{\min}\le16000mB+2.
$$

[OrbitJob.digit](source/OrbitJob.lean) uses that grid for the high digits. It retains the lower-level clock jobs and the direct low-digit input. [OrbitContext.from_circuits](source/OrbitContext.lean) collects the resulting inputs into a terminal block.

## What the cylinder receives

[OrbitGuard.all_matrices](source/OrbitGuard.lean) selects one digit prime for the Galois field. It works for every subfield embedding. The output is the signed determinant inequality [RelativeGrid.ExactCap](source/DeterminantScale.lean), with the same precision for all directions on a scale. [OrbitGuard.cylinder](source/OrbitGuard.lean) combines it with the Super Zeta observation at unit normalization to bound the degree-24 cylinder.

These are separate consequences of the same prime inequality. A proof can use that inequality directly or use the signed observation version. The [exponent guide](Exponents.md) distinguishes the stock and positive scale parameters. The implementation credits the underlying [OpenAI math sources](https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1) under the [Apache 2.0 license](UPSTREAM-LICENSE).
