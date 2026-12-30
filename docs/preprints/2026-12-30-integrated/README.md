# The Prime Orb

**Tensor prices, prime cylinders and complex power towers**

Nick Scott · 30 December 2026

[Read the paper](ThePrimeOrb.pdf) · [Complete archive](ThePrimeOrb-Complete.zip) · [Submission source](ThePrimeOrb-Source.zip) · [Main TeX file](source/ThePrimeOrb.tex) · [Abstract and disclosure](Submission.txt) · [Checksums](SHA256SUMS)

I begin with the primes 5, 13 and 59. Their Frobenius permutations give the three possible signs on the prime cylinder. I compare the information in the signed sum, the two volumes and the turn sum. I then study sums on intervals of dilations and on power grids. The last three parts concern ordered products, the contribution of squares to a sum over composites and the coefficients at a parabolic fixed point.

This edition incorporates the eight manuscripts of the [previous edition](../2026-12-30/README.md) into the argument. It has one introduction, 125 numbered sections, three appendices and one bibliography. The [source concordance](verification/Coverage.tsv) records 93 passages. The [label table](verification/Labels.tsv) locates 744 earlier labels in the integrated paper. Definitions, hypotheses and inputs retain their roles. The full archive contains the editable earlier sources, originals, records and a linked guide to the individual passages.

| Pages | Contents |
|---:|---|
| 1–7 | Introduction and contents |
| 8–27 | I Integer separation and compatible prices |
| 28–55 | II Frobenius classes on the prime cylinder |
| 56–109 | III Prime sums on regular bands of dilations |
| 110–143 | IV Prime cylinders for automorphic L-functions |
| 144–174 | V Power grids and intervals at fourth powers |
| 175–212 | VI Ordered products and sums over split primes |
| 213–231 | VII The half-weighted composite sum |
| 232–261 | VIII Reciprocal complex power towers |
| 262–265 | A Dependence on the original separation argument |
| 266–267 | B A pole on the line Re s = 1/2 |
| 268 | C Editions of Liu used in the comparisons |
| 269–272 | Acknowledgement and references |

## Reproduce the checks

From the repository root, use Python 3.11 or later with assertions enabled. The first command uses only the standard library. It verifies both manifests, the upload ZIP, the original inputs, the concordance, the pinned reference files and the archived Lean evidence. It runs the eight integrated comparisons and 17 core calculations.

~~~sh
python -B docs/preprints/2026-12-30-integrated/Check.py
~~~

To run all the calculations, the historical comparisons and the PDF inspection I use Python 3.12, PowerShell 7 and two Python environments. The Part IV records specify a different version of python-flint. The script runs each set in a temporary directory.

~~~sh
PAPER=docs/preprints/2026-12-30-integrated
python3 -m venv .paper
python3 -m venv .cylinder
.paper/bin/python -m pip install -r "$PAPER/requirements.txt"
.cylinder/bin/python -m pip install -r "$PAPER/requirements-PartIV.txt"
.paper/bin/python -B "$PAPER/Check.py" --all --part-iv-python .cylinder/bin/python
~~~

In Windows PowerShell use the corresponding paths.

~~~powershell
$paper = 'docs/preprints/2026-12-30-integrated'
python -m venv .paper
python -m venv .cylinder
& ./.paper/Scripts/python.exe -m pip install -r "$paper/requirements.txt"
& ./.cylinder/Scripts/python.exe -m pip install -r "$paper/requirements-PartIV.txt"
& ./.paper/Scripts/python.exe -B "$paper/Check.py" --all --part-iv-python ./.cylinder/Scripts/python.exe
~~~

| Option | Check |
|---|---|
| `--only-hashes` | Both inventories, source concordance, ZIP and reference files |
| `--receipts` | The saved Lean evidence and the eight comparisons |
| `--full` | All 22 main programs including the two large prime lists |
| `--earlier` | Three December and seven August checks |
| `--cylinder` | Earlier Part IV calculations. Run with the separate cylinder interpreter |
| `--history` | Six comparison archives, the earlier checks and the Phase II graph |
| `--pdf` | PDF, links, page numbers and bookmarks |
| `--portable` | Fresh pdfLaTeX build of the upload ZIP and structural comparison |
| `--pages` | Reference page images, annotations and the five earlier typeset sources |

[Main calculations](verification/Calculations.txt) · [Eight further comparisons](verification/Integrated.txt) · [Earlier calculations](verification/Earlier.txt) · [Cylinder](verification/CylinderRerun.txt) · [Page check](verification/Typeset.txt) · [History](verification/History.txt) · [GitHub Actions](../../../.github/workflows/prime-orb-integrated.yml)

## Typeset the paper

Extract [ThePrimeOrb-Source.zip](ThePrimeOrb-Source.zip) in an empty directory. It contains one main document, 55 other TeX files and ten illustrations. Run the following command three times, or until cross-references stabilize.

~~~sh
pdflatex -no-shell-escape -halt-on-error -interaction=nonstopmode -file-line-error ThePrimeOrb.tex
~~~

I compared all 272 rendered pages, 1,812 internal links, 138 bookmarks and 309 distinct URL targets against a clean build. The exact comparison used MiKTeX 25.12 with pdfTeX 1.40.28. The portable check allows differences in pagination. The [complete archive](ThePrimeOrb-Complete.zip) includes Verification.md, Coverage.md and the original programs. The [research table](verification/Research.tsv) lists the file hashes at the cited revisions.

## Lean 4.37.0

[Full build instructions](../../../verification/orb-turn-free/README.md#reproduction) · [Workflow](../../../.github/workflows/orb-turn-437.yml) · [Original successful run](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/actions/runs/52627740878) · [Permanent copy of the graph and logs](verification/prime-orb-turn-1.zip)

The full build requires the repository, the two external source revisions named in the instructions and the locked Lean packages. The [plan](verification/Sources.tsv) lists the 1,480 project modules. The [declaration table](verification/Lean.tsv) gives the 233 reported roots and identifies 47 additional theorem checks. I used the driver at [e9302fe59cc4](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/tree/e9302fe59cc429c719a5aa699a7a772f7a049647/verification/orb-turn-free). The saved graph records project edges. The kernel traversal also follows the upstream library.

The [fresh replay](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/actions/runs/52768352383) on revision 1c13bc0a3da8 reached the same 140,233 declarations from 233 roots with no missing entries. The [comparison](verification/CheckTurnRerun.py) checks that every one of the 1,490 extracted files in the two Actions archives agrees byte for byte. The [transcript](verification/Actions-1c13bc0a3da8.log) gives the corresponding output.

The turn-weight build retains 77 OpenAI modules and imports no OpenAI Tensor or Price module. The uniform square bound in [TurnSlack](../../../verification/orb-turn-free/proofs/TurnSlack.lean) is a hypothesis. The earlier [price comparison](../2026-12-28/README.md), [integer tests](../2026-12-29/README.md) and [Phase II evidence](../../../verification/prime-orb-phase2/README.md) have their own proof inventories. Six [historical job archives](verification/comparisons) accompany the three earlier comparisons of 488, 495 and 530 targets. The [history checker](verification/CheckHistory.py) reads the corresponding original scripts and the saved Phase II evidence.

See the [source ledger](../../../verification/orb-turn-free/Ledger.md), [Prime Orb notice](../../../verification/liu-cylinder/research/prime-orb/NOTICE.md), [archive credits](../../../standalone/NOTICE.md) and [OpenAI license](../../../vendor/openai-math/lean/LICENSE). The scope of each result is given in the paper and the accompanying verification notes.
