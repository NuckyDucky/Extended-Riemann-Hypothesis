# A signed prime window for Dedekind zeta

For a number field $K$, I count the prime ideals above each rational prime $p$ whose residue degree is one. Call that count $r_K(p)$. Lean checks the weight $(1-r_K(p))\log p$ at every rational prime, including the ramified primes. The sign comes from subtracting the field's coefficient from the ordinary von Mangoldt coefficient. [Residue-degree count](DedekindRationalLogDerivative.lean) · [Prime score and finite sum](DedekindPositivePrimeArea.lean)

At $p^k$ the field's coefficient in $-\zeta'_K/\zeta_K$ is

$$
\log p \sum_{\substack{\mathfrak p\mid p\\ f(\mathfrak p/p)\mid k}}f(\mathfrak p/p).
$$

The sum of residue degrees is at most $[K:\mathbb Q]$. This puts the correction for $k\ge2$ in the holomorphic half-plane $\Re s>1/2$. I also multiply each zeta by $s-1$ and use its analytic value at one. Subtracting the two logarithmic derivatives cancels the contribution of $s-1$. Ordinary RH makes the rational logarithmic derivative of that pole-removed function holomorphic throughout the half-plane. The shifted Mellin transform then has a pole at $w-1/2$ for a field zero at $w$ to the right of the critical line. [Euler series](DedekindRationalLogDerivative.lean) · [Pole removal](DedekindZetaRegularization.lean) · [Prime-power correction](RationalPrimePowers.lean) · [Mellin pole](DyadicPoleData.lean)

## The remaining arithmetic estimate

Set

$$
S_K(x)=\sum_{\substack{p\text{ prime}\\x/2\le p<x}} (1-r_K(p))\log p,\qquad
A_K(U,\delta)=\int_U^{(1+\delta)U}\max(0,e^{-u/2} S_K(e^u))\,du .
$$

For a fixed $0<\kappa<1$, the theorem takes ordinary RH and one $\delta>0$ for which $A_K(U,\delta)\le e^{\kappa U}$ at arbitrarily large $U$. It puts every Dedekind zero away from the pole at one in $\Re w\le1/2+\kappa$. This implication covers real zeros as well. With the estimate for every $0<\kappa<1/2$, reflection gives the critical-line statement for $K$. The area estimate for arbitrary fields is an explicit premise of the Lean theorem. [Fixed exponent and critical-line statements](DedekindPositivePrimeArea.lean) · [Area implication](DyadicWindowArea.lean)

The residue-degree formula follows the rational-prime regrouping used for the discriminant $-23$ class factor. I use Axiom Math's prime-ideal Euler product and mixed theta continuation, and Alpöge's signed-window argument from the pinned Deicyde reconstruction. The ordinary RH input has the same statement as Alpöge's `riemannHypothesis`. [Earlier regrouping](Discriminant23RationalLogRegroup.lean) · [Axiom Math's Euler coefficients](https://github.com/AxiomMath/erh-totally-real/blob/c578e9b1b80b7d649bde82eb8f0ff02d176ae301/lean/New/Reduction/Zeros/PrimeError.lean#L74) · [Landau window theorem](https://github.com/Deicyde/riemann-hypothesis/blob/ba2a065656ec7c638baa601994de3e0245ff6665/src/Development/AutomorphicArithmetic/DedekindLFunctions/LandauTheorems/landauWindow.lean) · [Ordinary RH theorem](https://github.com/leanprover-community/riemann-hypothesis/blob/main/src/Main.lean)

The positive area also has an exact finite-sum formula from one integer polynomial per field. [Factorial remainders and prime products](dedekind-factorial-cells.md)

The field prime product in each late cell is the cardinality of one polynomial quotient. Given ordinary RH and Baiying Liu’s CM theorem, the area estimate is only needed for the non-CM fields in the reduced Galois family. [Quotient formula](dedekind-factorial-index.md) · [CM transfer and Liu’s arithmetic input](liu-cm-transfer.md)

The centered criterion uses the exact integer count in each cell as its reference. Its all-field implication takes the centered positive-area estimate for rational Galois fields as its sole mathematical premise. [Centered split-prime criterion](dedekind-centered-prime-area.md)

## Reproducibility

Use Lean `4.35.0-rc3` and PowerShell 7.4 or later. Start with the pinned Lake library paths and the compiled imports from the [mixed theta replay](README.md#replay), [prime-log replay](discriminant23-after-axiom.md#replay) and [spectral-log replay](discriminant23-spectral-log.md#replay). Pass those directories as `$imports`. In this directory run

~~~powershell
& ./replay-discriminant23-prime-areas.ps1 -GeneralDedekind -LeanBin '<pinned-lean-bin>' -ImportPaths $imports -OutputFolder '<fresh-output>'
~~~

The replay compiles the field fibers and the area receiver, then builds the three new modules and checks the transitive axiom reports. [Replay output](dedekind-prime-area-replay-and-axioms.txt)
