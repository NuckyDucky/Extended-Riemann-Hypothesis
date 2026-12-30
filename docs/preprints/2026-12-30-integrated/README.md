# The Prime Orb

**Tensor prices, prime cylinders and complex power towers**

Nick Scott · 30 December 2026

[Read the paper](ThePrimeOrb.pdf) · [Complete archive](ThePrimeOrb-Complete.zip) · [Submission source](ThePrimeOrb-Source.zip) · [Main TeX file](source/ThePrimeOrb.tex) · [Abstract and disclosure](Submission.txt) · [Checksums](SHA256SUMS)

I begin with the primes 5, 13 and 59. Their Frobenius permutations give the three possible signs on the prime cylinder. I compare the information in the signed sum, the two volumes and the turn sum. I then study sums on intervals of dilations and on power grids. The last three parts concern ordered products, the contribution of squares to a sum over composites and the coefficients at a parabolic fixed point.

This edition incorporates the eight manuscripts of the [previous edition](../2026-12-30/README.md) into the argument. It has one introduction, 125 numbered sections, three appendices and one bibliography. The [source concordance](#source-concordance) records 93 passages. I give the same [table in TSV](verification/Coverage.tsv). The [label table](verification/Labels.tsv) locates 744 earlier labels in the integrated paper. Definitions, hypotheses and inputs retain their roles. The full archive contains the editable earlier sources, originals, records and a linked guide to the individual passages.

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

### Earlier cylinder results

The [first run](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/actions/runs/52006279322/job/160797982033) and the [second run](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/actions/runs/52671023835/job/163002220247) each replayed 1,553 declarations in 48 modules and imported the 44 roots together. The [comparison](verification/CheckCylinderReplay.py) checks both archives. All 52 logs agree. The reports differ only in the elapsed times. The history command also checks the 48 source files against the recorded digests.

## Source concordance

To find an argument from an earlier manuscript, open its title below. The first column gives the original lines in the [complete archive](ThePrimeOrb-Complete.zip). The page gives the first location in the continuous edition. The next link opens the relevant TeX source. For the three short notes I use the revised TeX texts.

<details>
<summary>How much of the tensor price can I rebuild?</summary>

The earlier source is `editions/Orb28/main.tex`.

| Lines | Part | Page | Location | Subject |
|---:|:---:|---:|---|---|
| 66–87 | I | [26](ThePrimeOrb.pdf#page=26) | [Definition 10.1](source/Price.tex#L65) | Price pair, sampling, product formula, field of reduction and global inclusion. |
| 88–120 | A | [262](ThePrimeOrb.pdf#page=262) | [§A.1](source/Evidence.tex#L10) | Original union, diagram and eight proof substitutions. |
| 121–228 | II | [36](ThePrimeOrb.pdf#page=36) | [§13.3](source/Endpoint.tex#L1) | Choice of output, order of the digit steps, reserve, gain budget, cutoff, strict threshold and decay. |
| 229–285 | I | [27](ThePrimeOrb.pdf#page=27) | [Input 10.2](source/Price.tex#L124) | Diagram, order, square, sign tables and dual bound. See also §2, Input 9.10 and Theorem 10.3. |
| 286–306 | I | [18](ThePrimeOrb.pdf#page=18) | [Proposition 8.2](source/Matching.tex#L46) | Modular fit and the obstruction. |
| 307–333 | I | [23](ThePrimeOrb.pdf#page=23) | [§9.4](source/Patch.tex#L1) | Two schedules, full slot and quotient of widths. |
| 334–345 | A | [262](ThePrimeOrb.pdf#page=262) | [§A.1](source/Evidence.tex#L10) | The entry into the construction and the application alone. |
| 346–400 | I | [18](ThePrimeOrb.pdf#page=18) | [Theorem 8.3](source/Matching.tex#L87) | Height and parity at the boundary, matching, width condition and example. |
| 401–456 | A | [262](ThePrimeOrb.pdf#page=262) | [§A.1](source/Evidence.tex#L10) | Historical comparisons for the obstruction and the pair, width projection. |
| 457–518 | I | [22](ThePrimeOrb.pdf#page=22) | [Proposition 9.5](source/Descent.tex#L35) | Energy, strict ceilings, precision and depth. Counts in Appendix A. |

</details>

<details>
<summary>Where do the integer tests come from?</summary>

The earlier source is `editions/PhaseII/main.tex`.

| Lines | Part | Page | Location | Subject |
|---:|:---:|---:|---|---|
| 79–102 | I | [8](ThePrimeOrb.pdf#page=8) | [§2](source/Introduction.tex#L1) | Signed cyclic contraction, list and height normalization. |
| 103–115 | A | [263](ThePrimeOrb.pdf#page=263) | [§A.2](source/Evidence.tex#L103) | Two routes to the price pair and its diagram. |
| 116–173 | I | [9](ThePrimeOrb.pdf#page=9) | [§3](source/Walk.tex#L1) | Small integer steps and real spans with the same coefficients. The statements are Theorems 2.1 and 2.2. |
| 174–216 | I | [11](ThePrimeOrb.pdf#page=11) | [§4](source/Polynomial.tex#L1) | Vanishing criterion and coefficient bound. |
| 217–229 | I | [12](ThePrimeOrb.pdf#page=12) | [Remark 4.3](source/Polynomial.tex#L75) | Vanishing on coordinate subspaces. |
| 230–262 | I | [15](ThePrimeOrb.pdf#page=15) | [Proposition 6.2](source/Strips.tex#L89) | Equal lengths and choice of output, using the flag construction in twostrips. |
| 263–288 | I | [15](ThePrimeOrb.pdf#page=15) | [Input 6.3](source/Ranges.tex#L12) | Six ranges with their heights, maxima at width 1000 and the two extra columns. |
| 289–347 | I | [23](ThePrimeOrb.pdf#page=23) | [§9.4](source/Patch.tex#L1) | Menu, single phase, cut, support, fixed-leg bound and simultaneous intervals. |
| 348–404 | I | [20](ThePrimeOrb.pdf#page=20) | [Theorem 9.2](source/Polygons.tex#L80) | Polygon criteria including the square and the zero exponent case. |
| 405–453 | I | [16](ThePrimeOrb.pdf#page=16) | [§7](source/Pivot.tex#L1) | Area normalization, test cost and exact pivot example. Substitutions in Appendix A. |
| 454–511 | II | [32](ThePrimeOrb.pdf#page=32) | [§12](source/Observations.tex#L1) | Cyclic reconstruction, sine masks, equality, erasure costs and signed pair estimates. |
| 512–568 | A | [263](ThePrimeOrb.pdf#page=263) | [§A.2](source/Evidence.tex#L103) | Fast and polygon routes, first entries, retained names and alternate proofs. |

</details>

<details>
<summary>The width transition for a fixed prime row</summary>

The earlier source is `baseline/source/manuscripts/Width.tex`.

| Lines | Part | Page | Location | Subject |
|---:|:---:|---:|---|---|
| 3–36 | III | [103](ThePrimeOrb.pdf#page=103) | [§37](source/RowsWidth.tex#L1) | Two normalizations, feasibility and the shifted transition. |
| 37–62 | III | [104](ThePrimeOrb.pdf#page=104) | [§37.2](source/RowsWidth.tex#L55) | Half-open interval estimate and both lower constructions. |
| 63–116 | III | [106](ThePrimeOrb.pdf#page=106) | [§37.3](source/RowsWidth.tex#L83) | Elementary upper estimate, growing moment and sieve. |
| 117–170 | III | [107](ThePrimeOrb.pdf#page=107) | [§37.4](source/RowsWidth.tex#L137) | Signed orders, smoothing and square estimate independent of components. |
| 171–186 | III | [109](ThePrimeOrb.pdf#page=109) | [§37.5](source/RowsWidth.tex#L193) | Exceptional lengths, common dip and swept plan costs. |

</details>

<details>
<summary>Prime Squares and a One-Sided Test for Dedekind Zeta Zeros</summary>

The earlier source is `editions/PrimeSquares/main.tex`.

| Lines | Part | Page | Location | Subject |
|---:|:---:|---:|---|---|
| 46–59 | V | [144](ThePrimeOrb.pdf#page=144) | [§52](source/PrimeGrids.tex#L11) | Irrational coefficient at a common zero. |
| 60–118 | V | [144](ThePrimeOrb.pdf#page=144) | [§53](source/PrimeGrids.tex#L32) | Two rectangles, orientation, power sampling and the dyadic exponent. |
| 119–213 | V | [146](ThePrimeOrb.pdf#page=146) | [§54](source/PrimeGrids.tex#L91) | Multiplier, envelope, one-sided transform and Chebotarev bound. |
| 214–291 | V | [148](ThePrimeOrb.pdf#page=148) | [§55](source/PrimeGrids.tex#L186) | Central term, involutions, prime-square drift and the attained supremum. |
| 292–371 | V | [150](ThePrimeOrb.pdf#page=150) | [§56](source/PrimeGrids.tex#L264) | A single chosen dilation at each square and the uniform estimate. |
| 372–416 | V | [152](ThePrimeOrb.pdf#page=152) | [§57](source/PrimeGrids.tex#L344) | Dottie coefficient, quantitative alternative and relative orders. |
| 417–452 | V | [153](ThePrimeOrb.pdf#page=153) | [§58](source/PrimeGrids.tex#L389) | Splitting test and correction at the central point. |
| 453–544 | V | [154](ThePrimeOrb.pdf#page=154) | [§59](source/PrimeGrids.tex#L427) | Sextic positivity and both signs on longer rows. |
| 545–617 | VII | [213](ThePrimeOrb.pdf#page=213) | [§95](source/SquareWeight.tex#L11) | Construction from the Liu weight, arbitrary coefficient on squares, half-weight theorem and powers. |
| 618–628 | VII | [214](ThePrimeOrb.pdf#page=214) | [§95.1](source/SquareWeight.tex#L86) | Conditional upper bound, external source and scope of the area calculation. |
| 629–665 | V | [168](ThePrimeOrb.pdf#page=168) | [§68](source/ClassMeasures.tex#L11) | Two dilations, positive weights and monotone increments. |
| 666–737 | V | [169](ThePrimeOrb.pdf#page=169) | [§69](source/ClassMeasures.tex#L51) | Tent transforms, two progressions and a shrinking interval. |
| 738–783 | V | [171](ThePrimeOrb.pdf#page=171) | [§70](source/ClassMeasures.tex#L123) | Finite-order fields, joint moments and omitted embedding. |
| 784–824 | V | [173](ThePrimeOrb.pdf#page=173) | [§71](source/ClassMeasures.tex#L169) | Optimal loss for the stated coprime factorization lemma. |
| 825–862 | VII | [215](ThePrimeOrb.pdf#page=215) | [§96](source/SquareWeight.tex#L101) | Cumulative identity, passage from integer to real arguments and criterion. |
| 863–865 | Back matter | [269](ThePrimeOrb.pdf#page=269) | [Acknowledgement](source/References.tex#L3) | Disclosure of assistance. |
| 866–893 | C | [268](ThePrimeOrb.pdf#page=268) | [Appendix C](source/Editions.tex#L2) | Seventeen editions with the pages used. |

</details>

<details>
<summary>Quaternion Integration of Closed Rectangles</summary>

The earlier source is `editions/Rectangles/main.tex`.

| Lines | Part | Page | Location | Subject |
|---:|:---:|---:|---|---|
| 45–92 | VI | [175](ThePrimeOrb.pdf#page=175) | [§72](source/ClosedWalks.tex#L12) | Energy, vector area, subdivision, mixed coefficient and planar closure. |
| 93–155 | VI | [175](ThePrimeOrb.pdf#page=175) | [§73](source/ClosedWalks.tex#L65) | Three weighted sums and the continuous product integral. |
| 156–207 | VI | [176](ThePrimeOrb.pdf#page=176) | [§74](source/ClosedWalks.tex#L128) | Degree-four commutator, adjacent swaps and sharp reversal. |
| 208–279 | VI | [177](ThePrimeOrb.pdf#page=177) | [§75](source/ClosedWalks.tex#L180) | Fit, endpoints, common radius, Hamilton pair and residual chord. |
| 280–348 | VI | [178](ThePrimeOrb.pdf#page=178) | [§76](source/ClosedWalks.tex#L255) | Pooling and the limit for overlapping rows. |
| 349–426 | VI | [179](ThePrimeOrb.pdf#page=179) | [§77](source/SplitWeights.tex#L12) | Ordered roots, split tent, two examples and exact bounds. |
| 427–504 | VI | [180](ThePrimeOrb.pdf#page=180) | [§78](source/SplitWeights.tex#L107) | Limiting slope and comparison on dyadic and growing intervals. |
| 505–538 | VI | [182](ThePrimeOrb.pdf#page=182) | [§78.2](source/SplitWeights.tex#L194) | Single-sequence corollary of pairgrowth and finite checks. |

</details>

<details>
<summary>Two identity intervals and one split-prime reading</summary>

The earlier source is `baseline/source/manuscripts/Pair.tex`.

| Lines | Part | Page | Location | Subject |
|---:|:---:|---:|---|---|
| 3–43 | VI | [192](ThePrimeOrb.pdf#page=192) | [§85](source/PairOrders.tex#L1) | Two choices of signed function and both logarithmic exponents. |
| 44–65 | VI | [193](ThePrimeOrb.pdf#page=193) | [§85.2](source/PairOrders.tex#L51) | Correlation and prime powers. |
| 66–75 | VI | [179](ThePrimeOrb.pdf#page=179) | [§77](source/SplitWeights.tex#L12) | Sextic decoder with the discriminant identity. |
| 76–113 | VI | [193](ThePrimeOrb.pdf#page=193) | [§85.3](source/PairOrders.tex#L73) | Two forms, tent, signed sums and minimum over slopes. |
| 114–220 | VI | [194](ThePrimeOrb.pdf#page=194) | [§85.5](source/PairOrders.tex#L116) | Analytic modes, both kernels and progression proof. |
| 221–226 | Back matter | [269](ThePrimeOrb.pdf#page=269) | [References](source/References.tex) | Consolidated bibliography on pp. 269–272. Liu on p. 270, Ng on p. 271 and Serre on p. 272. |

</details>

<details>
<summary>One compact signed sum for all smooth dilations</summary>

The earlier source is `baseline/source/manuscripts/Slice.tex`.

| Lines | Part | Page | Location | Subject |
|---:|:---:|---:|---|---|
| 3–42 | VI | [196](ThePrimeOrb.pdf#page=196) | [§86](source/PairOrders.tex#L224) | Compact seven-interval sum. |
| 43–134 | VI | [197](ThePrimeOrb.pdf#page=197) | [Theorem 86.1](source/PairOrders.tex#L271) | Reversal of the differences and interpolation through s = 12. |
| 135–207 | VI | [199](ThePrimeOrb.pdf#page=199) | [§86.3](source/PairOrders.tex#L362) | Window identity and folding the difference. Finite checks. |
| 208–253 | VI | [201](ThePrimeOrb.pdf#page=201) | [§86.4](source/PairOrders.tex#L432) | Each sign and the lesser sign on long rows. Individual limsups on dyadic rows. |

</details>

<details>
<summary>Parabolic Quantization at the Dottie Point of Reciprocal Tetration</summary>

The earlier source is `editions/Dottie/main.tex`.

| Lines | Part | Page | Location | Subject |
|---:|:---:|---:|---|---|
| 38–58 | VIII | [236](ThePrimeOrb.pdf#page=236) | [§111](source/Quantization.tex#L21) | Reciprocal pair, logarithm and scalar iteration. See also §107. |
| 59–65 | VIII | [237](ThePrimeOrb.pdf#page=237) | [§112](source/Quantization.tex#L101) | Fixed pair, Jacobian and multiplier. |
| 66–79 | VIII | [249](ThePrimeOrb.pdf#page=249) | [Proposition 119.2](source/Quantization.tex#L771) | Leading displacement under a bounded shift. Centerline figure in Quantization-data. |
| 80–87 | VIII | [255](ThePrimeOrb.pdf#page=255) | [Figure 6](source/Quantization.tex#L925) | Parameter-plane detail. |
| 88–108 | VIII | [237](ThePrimeOrb.pdf#page=237) | [Proposition 112.1](source/Quantization.tex#L120) | Touchard germ, radius limitation, corrected order-23 check in §118. |
| 109–127 | VIII | [238](ThePrimeOrb.pdf#page=238) | [Proposition 112.2](source/Quantization.tex#L190) | Antiholomorphic square root, multipliers and parity. |
| 128–156 | VIII | [238](ThePrimeOrb.pdf#page=238) | [§113](source/LocalClock.tex#L1) | Explicit E,b expansions. Exact and numerical scope in §118. |
| 157–183 | VIII | [249](ThePrimeOrb.pdf#page=249) | [Hypothesis 119.1](source/Quantization.tex#L749) | H1 and the moving and fixed-phase equations with remainders. |
| 184–201 | VIII | [239](ThePrimeOrb.pdf#page=239) | [Theorem 113.1](source/LocalClock.tex#L36) | Recursion and first terms. |
| 202–208 | VIII | [250](ThePrimeOrb.pdf#page=250) | [Proposition 119.3](source/Quantization.tex#L805) | Cubic correction for the actual minimum and condition for equality. |
| 209–232 | VIII | [239](ThePrimeOrb.pdf#page=239) | [§113.1](source/LocalClock.tex#L34) | Exact odd terms, numerical values and pointers to higher orders. |
| 233–239 | VIII | [254](ThePrimeOrb.pdf#page=254) | [§121](source/Quantization.tex#L913) | Fitted shifts and sensitivity. |
| 240–245 | VIII | [250](ThePrimeOrb.pdf#page=250) | [Remark 119.4](source/Quantization.tex#L850) | Original question and the nondegeneracy examples. |
| 246–264 | VIII | [239](ThePrimeOrb.pdf#page=239) | [§113.1](source/LocalClock.tex#L34) | Ordinary tower expansion. Coefficient comparison in §118. |
| 265–288 | VIII | [246](ThePrimeOrb.pdf#page=246) | [§118](source/Quantization.tex#L629) | Order-by-order denominator comparison, now with binary valuations. |
| 289–310 | VIII | [246](ThePrimeOrb.pdf#page=246) | [Proposition 117.2](source/Quantization.tex#L580) | General algebra criterion and proof by the contribution from k = m. |
| 311–328 | VIII | [245](ThePrimeOrb.pdf#page=245) | [Lemma 117.1](source/Quantization.tex#L535) | Two-branch inversion estimate and ratio. |
| 329–395 | VIII | [243](ThePrimeOrb.pdf#page=243) | [§116](source/Quantization.tex#L401) | All-order fold proof, coefficient array, finite residue support, reference series and reversion. |
| 396–403 | VIII | [240](ThePrimeOrb.pdf#page=240) | [§113.3](source/LocalClock.tex#L106) | August T2, its proved two-tower assertion, wider formulation and odd content. |
| 404–439 | VIII | [254](ThePrimeOrb.pdf#page=254) | [§121](source/Quantization.tex#L913) | Fifteen comparisons, six extrapolations, model choice, centerline and parity panels. |
| 440–466 | VIII | [256](ThePrimeOrb.pdf#page=256) | [§122](source/Profiles.tex#L1) | Normalized profiles and resolution. |
| 467–493 | VIII | [258](ThePrimeOrb.pdf#page=258) | [§123](source/Profiles.tex#L41) | Analytic hypothesis, convergence question and measurement. Figure in Quantization-data. |
| 494–503 | VIII | [251](ThePrimeOrb.pdf#page=251) | [§119.1](source/Quantization.tex#L881) | Branch periods. Numerical comparison in §120. |
| 504–542 | VIII | [251](ThePrimeOrb.pdf#page=251) | [§120](source/Exits.tex#L1) | Common chart condition, integer shifts and exit measurement. |
| 543–558 | VIII | [252](ThePrimeOrb.pdf#page=252) | [Remark 120.2](source/Exits.tex#L63) | Numerical comparison of eleven odd chambers with the local identity in periodbranch. |
| 559–599 | VIII | [253](ThePrimeOrb.pdf#page=253) | [Proposition 120.3](source/Exits.tex#L87) | Slopes, boundary layer, Lambert parametrization and multiplier locus. |
| 600–616 | VIII | [259](ThePrimeOrb.pdf#page=259) | [§123.1](source/Offset.tex#L1) | Two proposed estimates of the fractional displacement and measurement uncertainty. |
| 617–625 | VIII | [259](ThePrimeOrb.pdf#page=259) | [§124](source/Offset.tex#L35) | Questions about return and global profiles. |
| 626–680 | VIII | [260](ThePrimeOrb.pdf#page=260) | [§125](source/Offset.tex#L49) | Numerical uncertainty, comparison table, prior work and scope of scripts. |
| 681–683 | Back matter | [269](ThePrimeOrb.pdf#page=269) | [Acknowledgement](source/References.tex#L3) | Authorship and disclosure. |
| 684–709 | VIII | [247](ThePrimeOrb.pdf#page=247) | [§118.1](source/HigherCoefficients.tex#L1) | Higher coefficient polynomials and exact solvers. |

</details>

The source check verifies that the recorded ranges account for every nonblank body line once. It checks locations and labels. The comparison of the hypotheses, proofs and constants is an editorial and mathematical judgment.
