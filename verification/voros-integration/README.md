# Voros 2003: reference spectrum, Gaussian bridge and finite-grid moments

Development integration of André Voros, *Zeta functions for the Riemann zeros*, Annales de l'Institut Fourier 53 (2003), 665–699, [DOI 10.5802/aif.1955](https://doi.org/10.5802/aif.1955), especially §2.2 (19)–(27), §5 (86)–(90), pp. 687–688. See also the [2004 erratum](https://doi.org/10.5802/aif.2046). Voros's 2014 zero-set framework was already credited in the [archived source map](../../archive/2026-11-16-super-zeta-v001/source-map.md); this package adds the earlier Gaussian-specific comparison.

## Exact reference channels

Use the existing [Reference.eigenvalue](../../lean-ideal73/SuperZeta/Reference.lean), namely λ_n = π²(n+1/2)². On Re s > 1/2, split its double spectral sum by index parity. Put C(s)=2π^(-2s)2^(2s). Then
```math
R_+(s)+R_-(s)=A(s)\zeta(2s),\qquad R_+(s)-R_-(s)=C(s)\beta(2s),
\quad A(s)=2\pi^{-2s}(2^{2s}-1).
```
Here β is Mathlib's mod-four Dirichlet L-function, not a new placeholder. The normalized series are obtained by splitting the terms at 4n+1 and 4n+3. Their product gives A(s)C(s)ζ(2s)β(2s). The field identification is the classical Gaussian factorization, already proved in the project's [Gaussian Euler-product development](../../validation/dottie-score/dedekind-mixed-theta/DedekindGaussianEulerProduct.lean). This provides two independently readable arithmetic channels in a single reference lattice. The coupled root-sum identity in [UnitSpectrum](../../lean-ideal73/SuperZeta/UnitSpectrum.lean) identifies its corrected scalar reading with the total channel.

## Shadow spectra and equation (89)

The two shifted trivial-zero sequences are 5/2,9/2,… and 3/2,7/2,… . The missing first mode contributes 2^w. Their shadow sum is (2^w−1)ζ(w)−2^w; their difference plus 2^w is 2^wβ(w). The Lean module writes the sequences using scaled odd integers and removes precisely one term. These initial series equalities are proved on Re w > 1; use analytic continuation before applying them in other regions.

Voros equation (89) expresses his Gaussian inverse-zero spectrum V(s) in terms of the shadow sum and an integral I(s) of f'/f, where f(w)=(w−1)ζ_Q(i)(w). For 0<Re s<1/2, its cross-multiplied form is
```math
2\cos(\pi s)V(s)=-[(2^{2s}-1)\zeta(2s)-2^{2s}]
+\frac{\sin(2\pi s)}{\pi}I(s).
```
The apparent pole at t=1/2 in the split integrand must be treated through the regularized logarithmic derivative. The receiver rearranges this identity into the corrected reference reading, but takes the Voros identity itself as a hypothesis. It does not prove it from the zero list, or locate any zeros.

## Finite-grid and prime-kernel work

The existing [PacketDisk.uniform](../cylinder-channels/comparison/axis/collision/radix/phase/grid/estimates/PacketDisk.lean) controls approximation on each fixed disk. For the Gaussian field, let H(s)=A(s)^2 f(2s), B(s)=2s π^(-2s) Γ(2s)/A(s)^2. The completed function in the doubled coordinate is B(s)H(s). At s=1/4, assuming a nonzero center, Voros's first inverse-zero moment equals (log(BH))''/8. The new jet receiver proves the product rule and continuity at a nonzero zeroth jet. Remaining: connect derivatives of PacketDisk approximants by Cauchy's formula; certify central nonvanishing; prove the zero-product moment identity including multiplicity and branch conventions. Higher moments need their own transfer.

For real σ≥0, t≥1 the new kernel t^(-2σ)n^(-1/2−t) is bounded by n^(-1/2−t). A finite weighted estimate transfers any bound |a_n|≤d b_n. This is useful for the absolute-convergence tail; it does not control the segment 0<t<1 or establish a zero-exclusion estimate. To obtain the incomplete-gamma expression, prove the change of variables u=t log n in the integral over t>T>1/2 and justify the infinite-sum interchange with the field coefficient majorant.

## Modules and evidence

| Module | Scope |
| --- | --- |
| VorosReferenceSplit | Actual reference eigenvalues, zeta/beta channels and Gaussian product |
| VorosShadowSpectrum | Missing-mode and combined/difference identities in the convergent half-plane |
| VorosGaussianBridge | Algebraic receiver conditional on equation (89) |
| VorosGridMoments | First-moment jet product and continuity; analytic transfer still open |
| VorosPrimeKernel | Real-parameter finite weighted bound; complex Mellin transform still open |

These are development sources, not an assertion of a completed new kernel certificate. See the Actions job and its source hashes, axiom reports and module replay receipts. The existing all-field endpoint and standalone proof export are unchanged. No new theorem is used as an assumption in that proof. The checker stages the repository's existing Spectrum and Reference sources, compiles using Lean 4.35.0 and the same pinned Mathlib, rejects unapproved axioms and calls LeanChecker.replayFromImports for each new module. This is a module replay against compiled imports, not an empty-kernel replay of all dependencies.

```sh
cd verification/voros-integration
lake exe cache get $(python3 -I -B check.py --imports)
python3 -I -B check.py --out /tmp/voros-integration
```
