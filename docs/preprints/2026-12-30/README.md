# The Prime Orb

**Tensor prices, prime cylinders and complex power towers**  
Nick Scott · 30 December 2026

[Read the 293-page paper](ThePrimeOrb.pdf) · [Download the complete archive](ThePrimeOrb-Complete.zip) · [Download the pdfLaTeX source](ThePrimeOrb-Source.zip) · [Browse the source](source/ThePrimeOrb.tex) · [SHA-256 checksums](SHA256SUMS)

I study integer tests for a crossing and apply the two compatible prices to the splitting field of the cubic $X^3-X-1$. I determine the Frobenius classes of the contributing primes from one exact unsigned volume. I also give a pole criterion for the turn sum over a regular band of dilations. The proof for unrestricted exponential lists uses the earlier separation theorem. Appendix A identifies the dependencies.

The examples on page 1 compare 5, 13 and 59. The index on page 205 links to the revised texts of eight earlier manuscripts. I use one numbering for the main paper. Each of the five earlier typeset papers keeps its local numbering.

| Pages | Contents |
|---:|---|
| 1–5 | Introduction and contents |
| 6–23 | Integer separation and compatible prices |
| 24–48 | Frobenius classes on the prime cylinder |
| 49–96 | Prime sums on regular bands of dilations |
| 97–130 | Prime cylinders for automorphic L-functions |
| 131–141 | Short intervals at fourth powers |
| 142–163 | Ordered products and sums over split primes |
| 164–179 | The half-weighted composite sum |
| 180–197 | Reciprocal complex power towers |
| 198–204 | Dependencies, a pole on the boundary and references |
| 205–293 | Index and eight revised manuscripts |

## Reproduce the calculations

For the shortest check, download [ThePrimeOrb-Complete.zip](ThePrimeOrb-Complete.zip), extract it into an empty directory and run the following two commands there with Python 3.11 or later. Both use only the standard library. They require no GitHub account.

~~~sh
python -B Reproduce.py
python -B verification/CheckReplay.py
~~~

The first command checks the file manifest and runs 17 calculations. The second compares the original hosted build with the source plan, axiom reports, theorem list and project graph. It reads the saved evidence. The separate Lean build below checks the proof terms again.

For all the checks, including the historical comparisons, clone the repository and run the following from its root.

~~~sh
git clone --depth 1 https://github.com/NuckyDucky/Extended-Riemann-Hypothesis.git
cd Extended-Riemann-Hypothesis
python -B docs/preprints/2026-12-30/Check.py
~~~

Use a virtual environment for the additional packages. The full run needs Python 3.12 with the [tested packages](requirements.txt) and PowerShell 7 on PATH. It runs 22 main calculations, ten checks associated with the earlier manuscripts and the historical comparisons.

~~~sh
python -m venv .venv
. .venv/bin/activate
python -m pip install -r docs/preprints/2026-12-30/requirements.txt
python -B docs/preprints/2026-12-30/Check.py --all
~~~

On Windows use PowerShell and activate the environment with `.\.venv\Scripts\Activate.ps1`. To run one part, use `--only-hashes`, `--receipts`, `--full`, `--earlier` or `--history`. The [launcher](Check.py) checks the distributed files and extracts a temporary copy. The [main transcript](verification/Calculations.txt), [earlier calculations](verification/Earlier.txt) and [historical comparisons](verification/History.txt) record the results.

## Build the paper

Extract [ThePrimeOrb-Source.zip](ThePrimeOrb-Source.zip) into a new directory. Run this command three times in that directory.

~~~sh
pdflatex -no-shell-escape -halt-on-error -interaction=nonstopmode -file-line-error ThePrimeOrb.tex
~~~

The source ZIP contains one main document and all its inputs. The complete archive also contains the editable sources for the earlier papers, their original editions, the supplementary calculations and the cited research notes. Its Verification.md explains the checks. The public August supplement has 27 files plus its manifest and keeps all seven checks.

For the reference pixel and link comparison, run `python -B docs/preprints/2026-12-30/Check.py --pages` from the repository root. I used pdfTeX 1.40.28 in MiKTeX 25.12. Fonts and page breaks can differ across TeX distributions. The [public build](../../../.github/workflows/prime-orb-paper.yml) also typesets the submission with pdfLaTeX on Linux.

## Lean 4.37.0

[Full build instructions](../../../verification/orb-turn-free/README.md#reproduction) · [Workflow](../../../.github/workflows/orb-turn-437.yml) · [Original successful run](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/actions/runs/52627740878) · [Permanent copy of the graph and logs](verification/prime-orb-turn-1.zip)

The full build requires the repository, the two external source revisions named in the instructions and the locked Lean packages. The [plan](verification/Sources.tsv) lists the 1,480 project modules. The [declaration table](verification/Lean.tsv) gives the 233 reported roots and identifies 47 additional theorem checks. I used the driver at [e9302fe59cc4](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/tree/e9302fe59cc429c719a5aa699a7a772f7a049647/verification/orb-turn-free). The saved graph records project edges. The kernel traversal also follows the upstream library.

The turn-weight build retains 77 OpenAI modules and imports no OpenAI Tensor or Price module. The uniform square bound in [TurnSlack](../../../verification/orb-turn-free/proofs/TurnSlack.lean) is a hypothesis. The earlier [price comparison](../2026-12-28/README.md), [integer tests](../2026-12-29/README.md) and [Phase II evidence](../../../verification/prime-orb-phase2/README.md) have their own proof inventories. Six [historical job archives](verification/comparisons) accompany the three earlier comparisons of 488, 495 and 530 targets. The [history checker](verification/CheckHistory.py) reads the corresponding original scripts and the saved Phase II evidence.

See the [source ledger](../../../verification/orb-turn-free/Ledger.md), [Prime Orb notice](../../../verification/liu-cylinder/research/prime-orb/NOTICE.md), [archive credits](../../../standalone/NOTICE.md) and [OpenAI license](../../../vendor/openai-math/lean/LICENSE). The scope of each result is given in the paper and the accompanying verification notes.
