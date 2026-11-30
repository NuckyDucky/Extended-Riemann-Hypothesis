# Relative split-prime areas

For a tower $\mathbb Q\subseteq K\subseteq L$, let $r_K(p)$ be the number of prime ideals in $K$ of norm $p$. Subtracting the centered score for $K$ from the score for $L$ cancels the integer count. The weight at $p$ is then $(r_K(p)-r_L(p))\log p$.

When both fields are Galois over $\mathbb Q$, complete splitting upstairs implies complete splitting downstairs. Write $d_K=[K:\mathbb Q]$ and $d_L=[L:\mathbb Q]$. Outside the discriminants, the relative weight is

$$
\begin{cases}
0 & \text{if }p\text{ does not split completely in }K,\\
d_K\log p & \text{if }p\text{ splits completely in }K\text{ only},\\
-(d_L-d_K)\log p & \text{if }p\text{ splits completely in }L.
\end{cases}
$$

On each sufficiently late cutoff cell $m<x\le m+1$, the sum of these weights over $m/2<p\le m$ is exactly the difference of the two centered scores $D_L(m)-D_K(m)$. [Prime weights and cell identity](DedekindRelativePrimeArea.lean)

For the discriminant $-23$ example, the lower field $F$ is quadratic and the upper field $L$ has degree six. If $C_J$ is the log mass of completely split primes in $J$ in the same window, the relative score is $2(C_F-3C_L)$. The factor of two agrees with the square of the class factor in the Dedekind factorization. [Discriminant $-23$ prime score](discriminant23-spectral-log.md) · [Continued factorization](DedekindDiscriminant23CompletedProduct.lean#L246)

## The area estimate for the quotient

Write $P_{L/K}(x)$ for the relative cell score at $x$. For each $0<\kappa<1/2$, the remaining estimate asks for one $\delta>0$ and arbitrarily large $U$ with

$$
\int_U^{(1+\delta)U} e^{-u/2}\max\bigl(0,P_{L/K}(e^u)\bigr)\,du \le e^{\kappa U}.
$$

Suppose $\zeta_L=g\zeta_K$ away from $w=1$, with $g$ entire. On $\Re w>1$, subtracting the upper field's ideal von Mangoldt series from the lower field's gives $g'/g$. The part from higher prime powers extends holomorphically to $\Re w>1/2$. A zero of $g$ in $1/2<\Re w<1$ would produce a pole in the shifted Mellin transform of the prime score. The cofinal area estimate excludes that pole by the Landau window theorem. [Logarithmic derivative and nonvanishing](DedekindRelativePrimeArea.lean)

For a solvable Galois extension $L/K$, Lean constructs that entire factor. If $K$ satisfies Dedekind RH, the relative area estimate gives Dedekind RH for $L$. The window argument itself uses holomorphy on $\Re w>1/2$ and the product identity on $\Re w>1$. [Entire relative factor](DedekindSolvableQuotient.lean) · [Half-plane area criterion](DedekindRelativePrimeArea.lean)

## The relative score for any Galois group

For a Galois field $L/\mathbb Q$ with group $G$, I take $K=L^{[G,G]}$. Write $R_J$ for the entire continuation of $(w-1)\zeta_J(w)$. The proof embeds the abelian field $K$ in a cyclotomic field, where the pole-removed zeta is given by a Dirichlet product with the principal factor regularized. The rational Dirichlet critical-line input covers $1/2<\Re w<1$. Mathlib supplies Dirichlet nonvanishing on $\Re w\ge 1$ away from the principal pole and the nonzero regularized value at $w=1$. Together these give $R_K(w)\ne0$ throughout $\Re w>1/2$. [Abelian denominator in Lean](DedekindRelativeGaloisArea.lean#L64) · [Alpöge's rational Dirichlet statement](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/Main.lean#L10) · [Mathlib's nonvanishing theorem](https://github.com/leanprover-community/mathlib4/blob/0493595ecd5da8ef14742febab99728f98e948e8/Mathlib/NumberTheory/LSeries/Nonvanishing.lean#L397)

The quotient $R_L/R_K$ is therefore holomorphic on $\Re w>1/2$ and has the same zeros as $R_L$ there. On $\Re w>1$ it agrees with $\zeta_L/\zeta_K$. The half-plane area criterion excludes its strip zeros to the right of the critical line, and the functional equation supplies the left half. The resulting all-field theorem takes rational Dirichlet GRH and the relative split-prime area estimate for each nonabelian rational Galois field. The estimate uses $D_L-D_{L^{[G,G]}}$ in the same late cells and remains an explicit premise. [All-field Lean implication](DedekindRelativeGaloisArea.lean#L145) · [Galois descent](DedekindCyclicZetaDescent.lean)

## Reproducibility

Follow the [centered split-prime replay](dedekind-centered-prime-area.md#reproducibility) for the pinned Lean binary and `$imports`. Compile the centered and relative modules together with

~~~powershell
& ./replay-discriminant23-prime-areas.ps1 -CenteredSplitCells -RelativeSplitCells -LeanBin '<pinned-lean-bin>' -ImportPaths $imports -OutputFolder '<fresh-output>'
~~~

[Source hashes, build results and axiom reports](dedekind-relative-galois-replay-and-axioms.txt)
