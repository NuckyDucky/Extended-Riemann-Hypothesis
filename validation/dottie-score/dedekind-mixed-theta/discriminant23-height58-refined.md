# The height-58 measuring disk

I take the center $c=3/4+58i$ and the closed radius $r=63/256$. If I retain lattice norms through $128$, integrate through $\log t=5$, and use $128$ panels of $24$ Gauss nodes, then Lean gives the exact reading to $10^{-48}$ for $0\le\Re w\le1$ and $|\Im w|\le59$. Both class combinations satisfy $|b|\le2$. [Refined quadrature proof](Discriminant23ClassMellinRefined.lean)

## Check the quadrature moments and Taylor tail

I round the Gauss nodes and weights on the denominator $10^{80}$. If I clear the common denominator in each moment, then Lean verifies the integer comparison for degrees $0$ through $47$. The moment error is at most $10^{-78}$. The same integer witness theorem also checks the node interval, nonnegative weights and their total allowance. [Integer witness](RationalPanelIntegerWitness.lean) · [Refined table](Gauss24RefinedTable.lean)

If the normalized rule integrates over $[0,L]$, has absolute weight sum at most $S$, and takes a density of norm at most $D$ there, then the Taylor remainder with $n$ terms is at most $LDS(Lr)^n/n!$ for $0\le\Re c\le1$, $\|w-c\|\le r$, and $Lr/(n+1)\le1/2$. The panel count can be any positive integer. For the original rule, the $32$-panel specialization gives the same coefficients as before. [Shared Taylor proof](RationalFoldedMellinTaylor.lean) · [Original-rule specialization](Discriminant23ClassMellinScaledCentered.lean)

For the height-$58$ disk, I use $48$ Taylor terms per reading. If the point lies in the disk, the remainder costs at most $10^{-52}$ on top of the $10^{-48}$ quadrature error. [Height-58 Taylor bound](Discriminant23ClassMellinRefinedTaylor.lean)

## Check both weighted readings

I save both coefficient lists on the denominator $2^{320}$. For the base reading, I multiply its polynomial by $w(1-w)$ and subtract $3/2$. If I use that polynomial and the class-character polynomial with their integer weights, Lean checks both weighted residuals against $1/20000$. It also checks the weight bounds $3\cdot10^{36}$ and $3\cdot10^{39}$. [Data](Height58RefinedDiskData.lean) · [Exact polynomial checks](Height58RefinedDiskChecks.lean)

If all $96$ saved coefficients are within $10^{-50}$ of their exact quadrature coefficients, then Lean gives nonvanishing for the two Dedekind readings and the Hecke factor throughout the disk. The coefficient comparisons are the numerical input to this declaration. [Disk theorem](DedekindDiscriminant23Height58RefinedDisk.lean) · [Exact statement and axioms](height58-refined-lean-audit.txt)

## Replay the enclosures

The two interval runs check all $96$ coefficients, reproduce the same saved integer table, and verify it against the Lean source. [Interval checker](check-discriminant23-height58-refined.py) · [Interval output](height58-refined-interval-replay.txt)

~~~text
uv run --with python-flint==0.9.0 python check-discriminant23-height58-refined.py --precision 432
uv run --with python-flint==0.9.0 python check-discriminant23-height58-refined.py --precision 512
~~~

Run the Lean replay with `-RefinedHeight58` and the compiled imports from `-CircleSamples`, `-FactorQuadrature`, and `-CenteredTaylor`. The switches can also run together in one output directory.

~~~powershell
& ./replay-height29-exact-bounds.ps1 -Lean '<pinned-lean-binary>' -OutputDirectory '<output>' -Imports $imports -CircleSamples -FactorQuadrature -CenteredTaylor -RefinedHeight58
~~~

## Check the 96 coefficients in the kernel

At degree $k$, I keep every moment $u^k/k!$ exact. Each of the 3,072 nodes has the same denominator $256\cdot10^{80}$ before exponentiation. I write the weight, the moment, and the three approximated factors over one denominator for the whole coefficient.

$$
D_k=(512\cdot10^{80})(256\cdot10^{80})^k k!\,(2^{256})^3.
$$

I use the two ordered phases at $3/4+58i$, the real exponential, and the two theta sums at the same node. Lean checks the fixed-point recurrences and the lattice multiplicities through norm 128. The exact finite quadrature coefficient differs from the resulting integer sum divided by $D_k$ by at most $10^{-52}$. [Theta bound](Discriminant23RefinedTheta.lean) · [Exact denominator and sums](Discriminant23RefinedCoefficientData.lean) · [Coefficient error](Discriminant23RefinedCoefficientError.lean)

I sum each group of four panels at its exact denominator and round the subtotal to the saved denominator $2^{320}$. Lean checks each subtotal with `decide +kernel`. The 32 roundings add at most $64/2^{320}$ to each coefficient's error. The kernel checks the 96 sums of those subtotals against the saved table with allowance $10^{-52}$. Together these bounds give the $10^{-50}$ enclosures that the disk theorem takes as its input. [Checked recurrences and subtotal assembly](Height58IntegerTrace/ArchiveChecked.lean) · [Integer comparisons](Height58IntegerTrace/StaticChecks.lean) · [Error transfer](Discriminant23RefinedIntegerComparison.lean)

If $|w-(3/4+58i)|\le63/256$, Lean gives nonvanishing at $w$ for the two Dedekind continuations and the Hecke character fold. The theorem takes only disk membership. Its axiom audit lists `propext`, `Classical.choice` and `Quot.sound`. [Lean theorem](DedekindDiscriminant23Height58KernelCertificate.lean) · [Replay and axiom audit](height58-kernel-replay-and-axioms.txt)

I regenerate the candidate data with `python generate-height58-integer-trace.py --emit Height58IntegerTrace`. The replay checks the data directly from the archived Lean modules.

~~~powershell
& ./replay-height29-exact-bounds.ps1 -Lean '<pinned-lean-binary>' -OutputDirectory '<output>' -Imports $imports -CircleSamples -FactorQuadrature -CenteredTaylor -RefinedHeight58Kernel
~~~

If I increase the panel count with height, the same grid gives a Taylor model with absolute error at most $10^{-75}$ at any requested finite height. [Scaled Taylor model and height-100 interval witness](discriminant23-height-scaled-taylor.md)
