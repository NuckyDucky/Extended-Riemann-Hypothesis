# The discriminant-23 Taylor model at a requested height

## Lean bounds the model

If I request height $T$, I set $H=\max(101,T)$ and take

$$
P=\left\lceil\frac{128}{17}(H+1)\right\rceil .
$$

If $|b|\le2$, both $c$ and $w=c+d$ have real part in $[0,1]$, $|\operatorname{Im} w|\le T$, and $|d|\le63/256$, then the 64-term Taylor model differs from the exact class Mellin reading by at most $10^{-75}$. I retain lattice norms through $200$ and integrate through $\log t=5$. At $T=101$ I use $768$ panels of $24$ nodes. [Lean statements](Discriminant23ClassMellinHeight101.lean)

If I use Cauchy radius $51/(H+1)$, then the outer exponential in the quadrature allowance stays at $e^{51}$. If I take $P$ as above, then the ratio of panel half-width to Cauchy radius is at most $5/768$. The kernel checks the existing grid's first $48$ moment errors against $1/(4\cdot10^{79})$. [Quadrature proof](RationalFoldedMellinQuadratureBound.lean) · [Exact moment comparisons](Gauss24RefinedFineMoments.lean)

## Lean keeps the Taylor moments exact

If I put the nodes and weights over $D$ and the integration length is the reduced rational $L=a/B$, then each node has denominator $d=2PDB$. With density and phase scales $A$ and $S$, the coefficient of degree $k$ has denominator $(2d)d^k k!AS$. If I use the height-58 grid and its archived samples, Lean recovers the archived numerator and denominator for every degree. [Integer formula and error bounds](RationalFoldedIntegerCoefficients.lean) · [Height-58 identities](Discriminant23RefinedCoefficientCompatibility.lean)

## The quadrature rule with exact moments

I take 96 dyadic nodes near the Chebyshev–Lobatto nodes. Each weight is the integral of its rational Lagrange basis polynomial over $[-1,1]$. Lean uses `decide +kernel` to check the integer equality for every degree from $0$ through $95$. It also verifies that the nodes lie in $[-1,1]$ and the weights are nonnegative and sum to two. If I use this rule, the moment-rounding term in the quadrature allowance is zero. [Exact rule](Chebyshev96ExactPanel.lean)

If I keep the same strip and Taylor disk hypotheses and take

$$
P=\left\lceil\frac{32}{51}(\max(101,T)+1)\right\rceil ,
$$

then Lean bounds the absolute model error by $10^{-77}$. At target height $101$, this uses $64$ panels of $96$ nodes, for $6{,}144$ node evaluations per model. The previous $768$ panels of $24$ nodes use $18{,}432$. The general declaration also accepts variable lattice cutoff, integration length and Taylor degree. [Lean statements](Discriminant23ClassMellinExactPanel.lean) · [Replay and axiom audit](exact-panel-taylor-lean-audit.txt)

## The next measuring disk

I take $c=3/4+100i$ and radius $63/256$. Arb encloses the $64$ coefficients for each reading and checks the weighted residuals over the full disk. Its error budgets, relative to the unit reading $-i$, are below $2.28\cdot10^{-8}$ for the base reading after clearing its pole and $1.41\cdot10^{-7}$ for the class character. The coefficient enclosures and reciprocal weights at this center are interval evidence. The Lean declaration for this update proves the analytic Taylor error. [Interval replay](probe-height100-disk.py)

If I use the 96-node rule on the same disk, Arb encloses the corresponding weighted error budgets below $2.28\cdot10^{-10}$ and $1.68\cdot10^{-9}$ respectively. [Interval replay](probe-height100-disk.py)

~~~sh
uv run --with python-flint==0.9.0 python probe-height100-disk.py --precision 512
uv run --with python-flint==0.9.0 python probe-height100-disk.py --precision 512 --exact-panels
~~~

## Replay the Lean declarations

If I have the compiled imports from the height-58 kernel replay, I can run just the new declarations. The replay prints the source hashes and rejects unexpected axioms. [Pinned toolchain and terminal output](height-scaled-taylor-lean-audit.txt)

~~~powershell
& ./replay-height29-exact-bounds.ps1 -Lean '<pinned-lean-binary>' -OutputDirectory '<output>' -Imports $imports -ScaledTaylor
~~~

If I have the compiled scaled Taylor imports, I can replay the exact-moment declarations on their own.

~~~powershell
& ./replay-height29-exact-bounds.ps1 -Lean '<pinned-lean-binary>' -OutputDirectory '<output>' -Imports $imports -ExactPanelTaylor
~~~
