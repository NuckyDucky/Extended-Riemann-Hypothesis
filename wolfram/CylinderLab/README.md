# Can the Prime Cylinder predict its own future?

**Complete scan through all primes below 2^38 = 274,877,906,944.** The frozen fit stops at 2^25. The test starts at 2^26. Open [Cylinder.html](Cylinder.html) locally to remove individual waves, or compare [sharp](raw.png) and [smoothed](smooth.png) screenshots. No network connection or installation is needed for the chart.

## 1. Can two integers reconstruct the signed turn?

Yes, with the reference choice of labeling. At 13 the pentagonal pair (17, −1) selects 4 mod 13. At 29 the pair (11, 5) selects 21 mod 29. The scalar eta coefficient is −1 in both cases. Those residues select opposite directions. The [argument and higher powers](Direction.md) explain the sign using the Hilbert class field.

The scan checked 10,866,266,172 primes with no disagreement. This includes 1,811,038,293 forward turns, 1,811,059,379 reverse turns, 1,811,029,519 green triangles, 5,433,138,980 swaps and the separate ramified prime. The [Wolfram replay](replay.log) covers both clocks and the signed quaternion in all 270 archived cases. [Higher powers](powers.json) extend the arithmetic test to 858 primitive prime-power cases.

## 2. Can we locate zeros from the moves and prime addresses?

The scalar trace of the move word, its full Euler powers and the known completion produced [42 positive candidates](frequencies.txt) below 50. Clock interpolation and turn handedness are unnecessary for this step. No zero list seeded the fit. The first three heights are 5.115683329, 7.159262291, 8.881396574. The six archived roots between 34 and 39 agree within 4 × 10⁻¹⁰ in the [cross-check](crosscheck.tsv).

An independent folded-theta calculation gives [42 sign changes](brackets.json) and [84 total zeros](winding.json) in the symmetric rectangle from real part −1 to 2 and imaginary part −50 to 50. The count includes multiplicities. Reflection accounts for all 84. This finite result concerns the completed cubic class factor. It neither tests arbitrary heights nor reports the independent TypeTheory job.

## 3. Can these frequencies forecast unseen signed area?

| Reading | Predictor | Correct signs | Correlation | RMS error | R² |
|---|---|---:|---:|---:|---:|
| raw | forecast | 1342 / 1536 | 0.919627 | 0.288519 | 0.845697 |
| raw | powers | 1000 / 1536 | -0.087375 | 0.735319 | -0.002252 |
| raw | scramble | 618 / 1536 | -0.335523 | 1.157195 | -1.482208 |
| smoothed | forecast | 1308 / 1316 | 0.999604 | 0.013248 | 0.999201 |
| smoothed | powers | 881 / 1316 | -0.092578 | 0.469390 | -0.002996 |
| smoothed | scramble | 495 / 1316 | -0.672910 | 0.852025 | -2.304734 |

The target is S(x)/√x. The smoothed rows use the same discrete Gaussian on both sides with σ = 0.10 in natural log cutoff. The power control omits the zero waves and the tiny gamma term. The scramble keeps the same wave amplitudes and changes phases. A large raw miss occurs at log₂ x = 28.406250, where the measurement is 1.208634 and the prediction is 0.076982. All misses are retained in [scores.tsv](scores.tsv) and [smooth.tsv](smooth.tsv).

### What changed in the last three doublings?

At 2^35 ≤ x < 2^38 the frozen forecast matched 331 of 384 sharp signs. Correlation in this stretch was 0.936497. On the full smoothed test, all 8 wrong signs occurred where the measured absolute area was below 0.0184. The largest absolute smoothed error anywhere was 0.032612.

The [frozen files](frozen.sha256) and [scanner summaries](prefixes.tsv) let you [recompute every discrete comparison](audit_forecast.py). Nearby readings share primes and overlapping smoothing windows, so sign counts describe this grid. They do not count independent trials.

The [separate continuous calculation](Forecast.md) gives a proposed uniform bound below 2 × 10⁻⁹ for σ = 0.20 with the frozen heights, and below 10⁻¹² with the refined heights. The derivation allows uncounted zeros off the line and uses an explicit small-prime correction. In the independent floating grid comparison at 1024 cutoffs below 2^34, the largest observed error is 2.44e-10 with the original frequencies. After refinement it is 4.88e-14. See [bounds.log](bounds.log) for interval arithmetic and [continuous.json](continuous.json) for numerical checks. The mathematical arguments have not been formalized in Lean.

## Reproduce locally

For a quick replay run `python -I -B audit_forecast.py` with Python 3.10 or newer. This verifies all six hashes and reproduces discrete results from summaries, including both controls. It does not redo the prime scan or interval enclosures. Each row of prefixes.tsv contains the first two lines of one wordK.txt file.

For a full scan use a fresh directory. The scanner refuses to replace completed octave files. Run from wolfram/CylinderLab in the complete ERH checkout. Large generated word arrays are excluded from Git.

1. Run build.cmd with MSVC 2022 x64, then spectrum.exe 1 25. A word record is a little-endian UInt32 with prime p in the upper bits and action id in the low three bits (0 swap, 1 fixed, 2 forward, 3 reverse, 4 ramified).
2. Use Python 3.12 with NumPy. Run fit.py and predict.py before looking at the holdout. [PLAN.md](PLAN.md) and [hashes](frozen.sha256) preserve this run. Different numerical libraries and line endings can change hashes. score.py verifies the original frozen files.
3. Run spectrum.exe 25 38 on a single worker. The optional STOP file stops this scanner at a segment boundary. Resume from the first unfinished exponent. The first line of wordK.txt gives K, counts of primes, fixed, forward, reverse, swap, ramified, and total signed log weight. The second is the 128 prefix sums excluding arrivals at the cutoff. The last contains cubic interpolation deposits for continuous checks.
4. Python 3.11 with python-flint 0.9.0 runs certify.py, count.py, refine.py and bounds.py in that order. The numerical Python environment runs powers.py, score.py, continuous.py, publish.py and report.py. Use node test.cjs with Playwright and Chrome for the local interaction checks.
5. Run wolframscript -file Replay.wls from this folder in a fresh Wolfram 15 kernel to compare [DirectedEta.wl](DirectedEta.wl) with the original HTML fixtures using the existing native geometry.

The forecast replay is independent of the Wolfram full-closure experiment.
