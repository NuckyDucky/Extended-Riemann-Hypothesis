# Liu's interval-and-tent Mellin multiplier

[Complete section-by-section comparison](../../docs/proofs/liu-alternative-erh.md) · [Lean source](LiuMellinKernel.lean) · [Source provenance](source.json)

This package formalizes a specific analytic interface from §21.5, equation (103), p. 167 of Baiying Liu's *An alternative proof of the extended Riemann hypothesis for Dedekind zeta functions*, dated 14 December 2026. The [comparison guide](../../docs/proofs/liu-alternative-erh.md) covers all 21 numbered sections and 81 numbered subsections of that paper and relates them to the repository's historical and current work.

## Mathematical result

For a real interval length $b>0$, define, away from $z=0$,

$$
M_b(z)=\frac{e^{bz}-1}{z}
       \left(\frac{\sinh(z/2)}{z/2}\right)^2.
$$

The Lean declarations prove that $M_b$ is analytic at every nonzero argument and

$$
\Re z\ne0\quad\Longrightarrow\quad M_b(z)\ne0.
$$

They also prove a general local transport theorem. Suppose $M,R,Q$ are analytic at $\rho$, $M(\rho)\ne0$, $c\ne0$, and in a punctured neighborhood of $\rho$,

$$
F(s)=\frac{c}{s-\rho}+R(s).
$$

Then there is an analytic $W$ at $\rho$ such that

$$
M(s)F(s)-Q(s)=\frac{cM(\rho)}{s-\rho}+W(s),
\qquad cM(\rho)\ne0.
$$

The converse transfer divides the nonzero residue by $M(\rho)$ using the analytic inverse of $M$. These statements are specialized to $M_b$ and to Liu's standard zeta coordinate $z=s-1$. They supply the same local analytic mechanism used in the existing [Gaussian multiplier module](../heat-landau-application/GaussianMultiplier.lean): multiplication by an analytic function that is nonzero at the point retains the nonzero principal part.

The exact coordinate conventions are:

| Coordinate | Definition | Relevant open strip |
| --- | --- | --- |
| Paper's Mellin variable $z$ | $M_b(z)$ | $-1/2<\Re z<0$ |
| Standard zeta argument $s$ | $M_b(s-1)$ | $1/2<\Re s<1$ |
| Repository's doubled spectral coordinate $w$ | $M_b(2w-1)$ | $1/4<\Re w<1/2$ |

The displayed quotients have removable singularities at zero in their classical analytic extensions. This module uses literal quotient definitions and states analyticity away from zero; it does not use Lean's totalized value at zero as that extension.

## Formal declarations and scope

All names below are in `ERH.ExternalResearch.LiuDirectComparison`.

| Result | Declarations |
| --- | --- |
| Explicit formula and nonvanishing | `mellinMultiplier_formula`, `mellinMultiplier_ne_zero` |
| Analytic multiplier and inverse | `mellinMultiplier_analyticAt`, `mellinMultiplier_inverse_analyticAt` |
| General principal-part transport in both directions | `analytic_multiplier_preserves_principal_part`, `analytic_multiplier_removes_principal_part` |
| Specialization to Liu's multiplier | `mellinMultiplier_preserves_principal_part`, `mellinMultiplier_removes_principal_part` |
| Standard zeta coordinate | `standardMultiplier_formula`, `standardMultiplier_analyticAt`, `standardMultiplier_ne_zero_on_strip`, `standardMultiplier_preserves_principal_part`, `standardMultiplier_removes_principal_part` |
| Doubled spectral coordinate | `doubledMultiplier_formula`, `doubledMultiplier_analyticAt`, `doubledMultiplier_ne_zero_on_strip` |

The source also audits the auxiliary nonvanishing results for the exponential, hyperbolic sine and individual factors. These are new elementary analytic proofs using Mathlib. The package neither assumes nor proves the paper's prime-discrepancy estimate or the Mellin integral identity in equation (103); the full paper is documented separately. It is not an added dependency of the existing all-field ERH declaration.

The finite comparison route is recorded against the precise [BalancedCounts interface](../cylinder-crossing/CylinderBalanced.lean), with links to its existing implication and compression calibration. The guide preserves that target's common-witness and uniformity requirements. No identification between Liu's tensor increment and the cylinder match count is introduced by this package.

## Reproduce the check

The isolated Lake package pins **Lean 4.35.0** and Mathlib **56a005855ea17e0b0958f73ec801ae140b0a1679**, matching the repository. From this directory, run:

```sh
lake exe cache get Mathlib.Analysis.Analytic.IsolatedZeros Mathlib.Analysis.Analytic.Constructions Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp Mathlib.Tactic.Linarith Mathlib.Tactic.NormNum Mathlib.Tactic.Ring
python3 -I -B check.py --out /tmp/erh-liu-comparison
```

The checker compiles the module into the selected output directory with warnings treated as errors, checks every listed theorem against the axiom allowlist, and uses the repository's `ReplayOne.lean` to run `LeanChecker.replayFromImports` on the newly built object. The replay checks this module against its compiled imports. Its scope differs from the existing complete ERH export's empty-kernel replay.

The allowed axioms are `propext`, `Classical.choice` and `Quot.sound`. Success ends with `LIU_MELLIN_COMPARISON_PASS` and a theorem count. The checker writes `build.log`, `replay.log` and `result.json`, including the compiler, Mathlib revision, theorem names and source SHA-256. The [GitHub workflow](../../.github/workflows/liu-direct-comparison.yml) reruns this check for package changes and uploads these records. A checked-in [evidence record](evidence/result.json) accompanies this integration.

## Attribution

The multiplier formula comes from [Liu's pinned author PDF](https://github.com/liubaiying101/An-alternative-proof-of-the-extended-Riemann-hypothesis-for-Dedekind-zeta-functions/blob/dfbaab576ab84a5f713e9fa6475eaa2b8973e659/arXiv_An%20alternative%20proof%20of%20the%20extended%20Riemann%20hypothesis%20for%20Dedekind%20zeta%20functions.pdf). The exact author commit, Git blob, byte count and SHA-256 are recorded in [source.json](source.json). The guide and Lean source are additions to this repository; the external manuscript is linked at its source.
