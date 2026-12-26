# Prime cylinders for automorphic L-functions

**Nick Scott · 26 December 2026 · Research preprint**

[Read the paper](PrimeCylinder.pdf) · [Edit the LaTeX](PrimeCylinder.tex) · [Browse proofs and calculations](../../../verification/grand-rh/README.md)

I recover the multiplicative coefficients from prime powers at every cutoff. I then ask how much a projection can save while preserving a specified arithmetic reading. The paper separates the classical disk equivalences, the conditional catalogue test, the written energy arguments and the finite price comparisons.

## Review record

This version received internal mathematical and computational review. It has not been externally peer reviewed.

- Sections 1–5 were checked against the formal hypotheses and the arithmetic truncation estimates. The finite optimization retains all closer poles in the Vandermonde argument. The catalogue test requires boundary data.
- Sections 6–8 were checked for pole conventions, the terminal tail, the rate of the zero sum, uniformity in degree and the prime-square correction. The growing upper estimate for the tower does not prove the required bound at arbitrarily late stages.
- Sections 9–12 were checked against the sign enumeration, independent lag calculations, the 168 two-piece scripts and the five prime windows. The length-seven coefficient gap in the catalogue was corrected to 9. The telescoping price includes the limiting product of the level ratios.
- Section 13 uses the [joint-price proof](../../../verification/grand-rh/notes/JointPrice.md) for its upper construction. The conditional estimates concern one preserved value per window. The two prices use the same selected subset.
- The [formal revision](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/commit/b46c4ccfc988830fe1e0b81f54c12b18d4f33611) passed [GitHub Actions](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/actions/runs/52006279322). The local Lean 4.37 replay covered 48 modules, 1,553 declarations and a joint import of 44 roots. The written analytic arguments and the Python calculations have separate verification scopes.

## Build the manuscript

Run the following in this directory with a recent LaTeX installation. The vector figures are included.

```sh
pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error PrimeCylinder.tex
pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error PrimeCylinder.tex
```

[Figures.py](Figures.py) regenerates the three vector PDFs with ReportLab 4.4.9 from the geometry and the [exact word comparisons](../../../verification/grand-rh/checks/BudgetTest.json). The source for the numerical evidence is linked in the verification guide.
