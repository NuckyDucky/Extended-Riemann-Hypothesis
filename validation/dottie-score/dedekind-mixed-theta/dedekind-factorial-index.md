# One quotient for the Dedekind prime-window product

Let $f$ be the monic minimal polynomial of an integral generator of $K$. Write $R_m$ for the falling-factorial remainder modulo $f$ and $P_m$ for the product of the primes $m/2<p\le m$. The existing product $Q_m$ raises each such prime to the number of distinct roots of the reduced gcd. For sufficiently large $m$ these roots count the degree-one primes of $K$. [Factorial remainder and prime weights](dedekind-factorial-cells.md)

For $m\ge4$ put

$$
L_m=\prod_{\substack{m/2<p\le m\\p\ {\rm prime}}}(p-1),\qquad
H_m(X)=X(X^{L_m}-1).
$$

For every prime $p$ in the cell, $p-1$ divides $L_m$, so $H_m$ vanishes on $\mathbb F_p$. Also $p$ cannot divide $q-1$ for a cell prime $q$. Since $q\le m<2p$, that would give $q=p+1$ with $p$ and $q$ both odd. Thus $p$ does not divide $L_m$, and the reduction of $H_m$ is squarefree. [Common exponent and separability](DedekindDyadicSquarefree.lean)

Lean proves

$$
Q_m=\#\bigl(\mathbb Z[X]/(f,R_m,H_m,P_m)\bigr)
$$

for the late cells, and the quotient counts the distinct factorial-gcd roots at every cell prime whenever $m\ge4$. Modulo $p$ the three polynomial relations give one gcd. Its degree counts the roots because it divides the split falling factorial and the squarefree polynomial $H_m$. The Chinese remainder theorem multiplies the local quotient cardinalities. At $p=23$ for the cubic $X^3-X-1$, a repeated root now contributes just once to the exponent of $23$. [Quotient counting](PolynomialQuotientCount.lean) · [Exact index and area transfer](DedekindFactorialLatticeIndex.lean)

The same cofinal area criterion now uses the logarithm of one quotient cardinality per cell. Since the index equals the existing prime product, this changes the form of the arithmetic estimate and leaves its bound to be proved.

## Reproducibility

Use the Lean toolchain from the [factorial-cell replay](dedekind-factorial-cells.md#reproducibility). Include its compiled output directory alongside its original import paths. Run

~~~
& ./replay-discriminant23-prime-areas.ps1 -IndexCells -LeanBin '<pinned-lean-bin>' -ImportPaths $imports -OutputFolder '<fresh-output>'
~~~

[Build and axiom audit](dedekind-index-and-cm-replay-and-axioms.txt)
