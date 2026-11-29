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

## The next measuring disk

I take $c=3/4+100i$ and radius $63/256$. Arb encloses the $64$ coefficients for each reading and checks the weighted residuals over the full disk. Its error budgets, relative to the unit reading $-i$, are below $2.28\cdot10^{-8}$ for the base reading after clearing its pole and $1.41\cdot10^{-7}$ for the class character. The coefficient enclosures and reciprocal weights at this center are interval evidence. The Lean declaration for this update proves the analytic Taylor error. [Interval replay](probe-height100-disk.py)

~~~sh
uv run --with python-flint==0.9.0 python probe-height100-disk.py --precision 512
~~~

## Replay the Lean declarations

If I have the compiled imports from the height-58 kernel replay, I can run just the new declarations. The replay prints the source hashes and rejects unexpected axioms. [Pinned toolchain and terminal output](height-scaled-taylor-lean-audit.txt)

~~~powershell
& ./replay-height29-exact-bounds.ps1 -Lean '<pinned-lean-binary>' -OutputDirectory '<output>' -Imports $imports -ScaledTaylor
~~~
