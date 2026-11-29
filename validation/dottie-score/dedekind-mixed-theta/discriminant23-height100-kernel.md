# The height-100 measuring disk

If $\lvert w-(3/4+100i)\rvert\le63/256$, then the continuations of the discriminant-23 Galois field and its quadratic subfield are nonzero at $w$, and the class-character fold is nonzero there too. The Lean declaration takes disk membership. [Lean theorem](DedekindDiscriminant23Height100KernelCertificate.lean)

## Compute both sets of Taylor coefficients

If I use the 96-node rule with 64 panels, the integration node is $n/2^{17}$. I keep the weight denominator separate. The degree-$k$ Taylor moment uses $(2^{17})^k k!$ in its denominator. The integer density and two phases use power-of-two scales. [Denominator proof](RationalFoldedSplitCoefficients.lean) · [Node and phase proof](Discriminant23Height100Exponentials.lean)

If I use the 320-bit enclosure of $2\pi/\sqrt{23}$, then Lean bounds the heat and the two theta values at every node. The integer coefficient divided by its denominator differs from the exact quadrature coefficient by at most $10^{-73}$ for every degree and either class combination. [Scale enclosure](Discriminant23ThetaScale320.lean) · [Theta proof](Discriminant23Height100Theta.lean) · [Coefficient error](Discriminant23Height100CoefficientError.lean)

I sum 32 two-panel blocks for each coefficient. If I round each subtotal to denominator $2^{384}$, the roundings cost at most $64/2^{384}$ in total. The kernel checks the recurrence for every node, each rounded block and all 128 final integer comparisons. The block comparison costs at most $10^{-74}$. Together these give $10^{-72}$ enclosures for both tables of 64 coefficients. [Integer assembly and error transfer](Discriminant23Height100IntegerComparison.lean) · [Final comparisons](Height100IntegerTrace/StaticChecks.lean)

## Use the reciprocal weights on the disk

If I multiply the base model by $w(1-w)$ and subtract $3/2$, I can check both weighted models against $-i$. Lean bounds the two shifted-product residuals by $10^{-8}$. With the coefficient enclosures and the analytic error on the disk, the two total budgets are each strictly below one. I transfer the resulting two nonvanishing readings to the field continuations and the class character at the same point. [Polynomial checks](Height100ExactDiskChecks.lean) · [Disk implication](DedekindDiscriminant23Height100ExactDisk.lean)

## Replay

Use the pinned Lean 4.35.0-rc3 toolchain and the compiled imports from the height-58 kernel and the [exact-panel Taylor replay](discriminant23-height-scaled-taylor.md). The Python generator uses integer arithmetic to regenerate the seed and trace tables in the output directory. Lean checks the regenerated tables. [Replay and axiom audit](height100-kernel-replay-and-axioms.txt)

~~~powershell
& ./replay-height29-exact-bounds.ps1 -Lean '<pinned-lean-binary>' -OutputDirectory '<output>' -Imports $imports -Height100Kernel -Python '<python-executable>'
~~~
