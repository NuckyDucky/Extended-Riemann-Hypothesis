# Studies in Arithmetic Tensor Prices, Frobenius Distributions and Complex Power Towers

*Demystifying OpenAI's Tensor Pricing and Further Investigations in Complex and Quaternionic Analysis*

Nick Scott · 31 December 2026 · 292 pages

[Paper](ThePrimeOrb.pdf) · [Complete archive](ThePrimeOrb-Complete.zip) · [LaTeX](ThePrimeOrb-Source.zip) · [Main source](source/ThePrimeOrb.tex) · [Abstract and disclosure](Submission.txt) · [Checksums](SHA256SUMS)

I give one continuous argument in nine parts, with 132 numbered sections, three appendices and one bibliography. The [30 December edition](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/tree/37339006c5313a5409f67c9778902947df572698/docs/preprints/2026-12-30-integrated) remains available. All 786 earlier labels retain their numbering. The [comparison](verification/Earlier.tsv) gives both sets of pages.

## The growing cylinder

[Figure 9 and the two recovery theorems](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/blob/main/docs/GrowingCylinder.md) · [Circle means](source/Growing.tex) · [Erased-root recovery](source/Recovery.tex) · [Blind trials](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/blob/main/archive/2026-12-31-prime-orb-v001/ellipse-research31/review-session/growing/reverse-test/Report.md)

The complete download includes the illustrated account in `docs/GrowingCylinder.md`.

## Additions

| Pages | Result |
|---:|---|
| 33–35 | I count the distinct roots at 23, calculate the change of sign and compare three rings of order 529. |
| 37–39 | I compare the two quadratic forms under multiplication by 23. |
| 114–115 | I determine the least uniform excess of a trigonometric majorant without a constant term and apply it to the prime sum. |
| 268–270 | I recover upper quadrant roots of $\cos^2 z=z^2$ from consecutive Mellin readings. |
| 270–271 | In Theorem 127.1 one increasing sequence of circles recovers every fixed root, even after arbitrary changes to finitely many coefficients. |
| 271–273 | In Theorem 128.2 two bands, each with one surviving site, determine a nonconstant affine filter when the survivors are distinct. I test its zero by radius and phase. Table 2 gives the finite experiment. |
| 273–277 | I determine the first cancellation of the ordered quaternion sums. The first full cancellation uses five sites in a prefix of length 382,168,939,937,894. |
| 277–281 | I give a bound for a common harmonic and recover real coefficients on 31 labelled primes. Two frequencies can leave the total undetermined. |
| 285 | Appendix A.5 identifies the accompanying calculations and proof records. |

The exact recovery formula uses meromorphic continuation. Table 2 reports errors from finite data. The extremal quaternion indices have written proofs and interval certificates. The uniform signed estimate for the long factor remains open. The earlier separation argument still supplies unrestricted exponential lists.

## Files and checks

The [source concordance](verification/Coverage.tsv) maps 93 passages from the eight original manuscripts. The [label concordance](verification/Labels.tsv) locates 744 original labels. The [current index](verification/Anchors.tsv) locates all 837 labels in this edition. The [evidence table](verification/Evidence.tsv) identifies the exact repository files used for the new links.

After extracting the complete archive, use a short local path on Windows. The following commands run from the directory containing this README. The first three use only the Python 3.11 standard library.

```sh
python -B Check.py
python -B archive/2026-12-30-prime-orb-lean-v001/Check.py
python -B archive/2026-12-31-prime-orb-v001/Check.py
```

From a repository checkout run the first command in this directory and the two archive commands from the repository root. The complete download also includes the prior verification package under `docs/preprints/2026-12-30-integrated/`. Its internal paths and checkers belong to the previous edition.

For the PDF inspection use a virtual environment with the two packages listed in [requirements.txt](requirements.txt).

```sh
python -m pip install -r requirements.txt
python -B CheckPages.py
python -B CheckPages.py --rebuild
```

The last command uses pdfLaTeX to typeset the source ZIP in a fresh directory and compares all rendered pages, labels, bookmarks and links. Use `--portable` in place of `--rebuild` to allow differences in the local TeX distribution. To typeset by hand, extract the source ZIP and run `pdflatex -no-shell-escape -halt-on-error ThePrimeOrb.tex` until references stabilize.

The document checks verify file identity, cross-references and rendering. The [December 30 proof files](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/tree/main/archive/2026-12-30-prime-orb-lean-v001) and [December 31 research archive](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/tree/main/archive/2026-12-31-prime-orb-v001) document the scope of Lean checking, dependency audits and numerical tests. The paper links to the individual statements and computations.
