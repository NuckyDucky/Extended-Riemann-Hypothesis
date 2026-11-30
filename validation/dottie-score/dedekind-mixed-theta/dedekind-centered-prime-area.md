# The centered Dedekind prime-window criterion

Let $K$ be a number field. Write $a_K(n)$ for the ideal von Mangoldt coefficient grouped by rational norm. I give each integer in the dyadic window a weight of one, then subtract $a_K(p)$ at each prime in the same window. On the cutoff cell $m<x\le m+1$ the score is

$$
D_K(m)=m-\lfloor m/2\rfloor-\sum_{\substack{m/2<p\le m\\p\ {\rm prime}}}a_K(p).
$$

The integer count and the prime sum use the same cell boundaries. For a Galois field of degree $n$, Lean shows that for $m\ge 2|\mathrm{disc}(K)|$ the last sum is $n$ times the log mass of the completely split primes in that cell. At an unramified power $p^j$ the coefficient is $n\log p$ if the common residue degree divides $j$, and zero otherwise. At a ramified prime the local formula uses the number of primes above $p$ times that degree in place of $n$. [Coefficient and split-prime calculation](DedekindGaloisSplitCells.lean) · [Centered cell identity](DedekindCenteredPrimeArea.lean)

## Pole cancellation

For $\Re w>1$ the constant coefficient series sums to $\zeta(w)$. With $R_K(w)=(w-1)\zeta_K(w)$ and $C_K(w)$ the higher-prime-power part of the field's von Mangoldt series, the centered prime series is

$$
\frac{R'_K(w)}{R_K(w)}
 +\left(\zeta(w)-\frac{1}{w-1}\right)+C_K(w).
$$

Lean proves that the term in parentheses extends to an entire function and that $C_K$ is holomorphic for $\Re w>1/2$. A field zero to the right of the critical line therefore gives a pole in the shifted Mellin calculation. The Landau window argument detects those poles, and the functional equation reflects the conclusion across the line. The theorem uses ordinary zeta's pole and its constant-series formula. The centered area estimate is its sole mathematical premise. [Analytic implication and exact premise](DedekindCenteredPrimeArea.lean) · [Galois descent](DedekindCyclicZetaDescent.lean)

## The estimate

Write $D_K(x)=D_K(m)$ on $m<x\le m+1$. For each $0<\kappa<1/2$, the target is one $\delta>0$ and arbitrarily large $U$ such that

$$
\int_U^{(1+\delta)U} \max(0,D_K(e^u))e^{-u/2}\,du \le e^{\kappa U}.
$$

Equivalently, use the exact finite cell sum from the archived area definition. The all-field theorem asks for this estimate over rational Galois fields. The earlier score compared the field log mass to the weighted rational prime mass. For the centered score the reference is the exact integer count. [Exact finite area](DyadicCellArea.lean) · [Earlier rational-prime comparison](dedekind-prime-area.md)

Liu's unramified Frobenius calculation gives the same coefficient, since the residue degree at an unramified prime is the order of Frobenius. The calculation here uses Mathlib's Galois ramification and inertia theorems with the project's existing norm coefficients. Liu's analytic endgame uses a Riesz-smoothed remainder for the field. [Liu's prime-power identity](https://github.com/liubaiying101/riemann-hypothesis-totally-real-CM/blob/ee6ba57de4dc211545a69dda5ffbf61a92501088/src/New/Reduction/NonAbelianFrobenius.lean#L680-L732) · [Liu's Riesz criterion](https://github.com/liubaiying101/riemann-hypothesis-totally-real-CM/blob/ee6ba57de4dc211545a69dda5ffbf61a92501088/src/New/Analytic/Endgame.lean#L386-L419)

In a solvable Galois tower, one can subtract the lower field's score and estimate the resulting signed prime sum for the entire relative zeta factor. [Relative split-prime criterion](dedekind-relative-prime-area.md)

## Reproducibility

Use the compiled outputs and import paths from the [factorial-cell replay](dedekind-factorial-cells.md#reproducibility). Add the paths from [replay-cyclic-euler.ps1](replay-cyclic-euler.ps1) with `-GlobalDescent`, including `.lake/super-zeta-cyclic-zeta-descent/lib` and `.lake/super-zeta-relative-dottie/lib` in the pinned Axiom checkout. Run

~~~powershell
& ./replay-discriminant23-prime-areas.ps1 -CenteredSplitCells -LeanBin '<pinned-lean-bin>' -ImportPaths $imports -OutputFolder '<fresh-output>'
~~~

[Source replay and axiom audit](dedekind-centered-split-replay-and-axioms.txt)
