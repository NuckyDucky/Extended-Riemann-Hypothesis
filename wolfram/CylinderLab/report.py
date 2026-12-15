import json, numpy as np
from pathlib import Path
stats=json.load(open('metrics.json'))
s=json.load(open('continuous.json'))
k=stats['upper_power']
c=stats['counts']
g=np.loadtxt('frequencies.txt')
q=Path('../../verification/sextic-reflected-count')
results=[]
for f in ['census','flipped_census']:
    for band in json.load(open(q/(f+'.json')))['bands']:
        for d in band['critical_line_root_brackets']:
            a,b=np.array(d['numerators'])/d['denominator']
            i=abs(g-a).argmin()
            results.append([g[i],a,b,max(abs(a-g[i]),abs(b-g[i]))])
assert len(set(r[0] for r in results))==len(results)==6 and max(x[-1] for x in results)<4.e-10
np.savetxt('crosscheck.tsv',results,header='fit\tbracket_lo\tbracket_hi\tmax_distance',delimiter='\t',fmt='%.15g')
raw=np.loadtxt('scores.tsv')
w=raw[np.argmax(abs(raw[:,1]-raw[:,2]))]
smooth=np.loadtxt('smooth.tsv')
late=raw[raw[:,0]>=35]
miss=smooth[smooth[:,1]*smooth[:,2]<=0]
extension=''
if k==38:
    extension=f'''### What changed in the last three doublings?

At 2^35 ≤ x < 2^38 the frozen forecast matched {sum(late[:,1]*late[:,2]>0)} of {len(late)} sharp signs. Correlation in this stretch was {np.corrcoef(late[:,1],late[:,2])[0,1]:.6f}. On the full smoothed test, all {len(miss)} wrong signs occurred where the measured absolute area was below {np.ceil(np.max(abs(miss[:,1]))*10000)/10000:.4f}. The largest absolute smoothed error anywhere was {stats['smoothed']['forecast']['max_error']:.6f}.

The [frozen files](frozen.sha256) and [scanner summaries](prefixes.tsv) let you [recompute every discrete comparison](audit_forecast.py). Nearby readings share primes and overlapping smoothing windows, so sign counts describe this grid. They do not count independent trials.
'''
tab=[]
for h in ['raw','smoothed']:
    m=stats[h]
    for mode in ['forecast','powers','scramble']:
        r=m[mode]
        tab.append(f"| {h} | {mode} | {r['same_sign']} / {m['n']} | {r['correlation']:.6f} | {r['rmse']:.6f} | {r['r2']:.6f} |")
table='\n'.join(tab)
a=s['0.2']
status='Complete' if k==38 else 'Interim'
Path('README.md').write_text(f"""# Can the Prime Cylinder predict its own future?

**{status} scan through all primes below 2^{k} = {2**k:,}.** The frozen fit stops at 2^25. The test starts at 2^26. Open [Cylinder.html](Cylinder.html) locally to remove individual waves, or compare [sharp](raw.png) and [smoothed](smooth.png) screenshots. No network connection or installation is needed for the chart.

## 1. Can two integers reconstruct the signed turn?

Yes, with the reference choice of labeling. At 13 the pentagonal pair (17, −1) selects 4 mod 13. At 29 the pair (11, 5) selects 21 mod 29. The scalar eta coefficient is −1 in both cases. Those residues select opposite directions. The [argument and higher powers](Direction.md) explain the sign using the Hilbert class field.

The scan checked {c['primes']:,} primes with no disagreement. This includes {c['forward']:,} forward turns, {c['reverse']:,} reverse turns, {c['fixed']:,} green triangles, {c['swaps']:,} swaps and the separate ramified prime. The [Wolfram replay](replay.log) covers both clocks and the signed quaternion in all 270 archived cases. [Higher powers](powers.json) extend the arithmetic test to 858 primitive prime-power cases.

## 2. Can we locate zeros from the moves and prime addresses?

The scalar trace of the move word, its full Euler powers and the known completion produced [42 positive candidates](frequencies.txt) below 50. Clock interpolation and turn handedness are unnecessary for this step. No zero list seeded the fit. The first three heights are {g[0]:.9f}, {g[1]:.9f}, {g[2]:.9f}. The six archived roots between 34 and 39 agree within 4 × 10⁻¹⁰ in the [cross-check](crosscheck.tsv).

An independent folded-theta calculation gives [42 sign changes](brackets.json) and [84 total zeros](winding.json) in the symmetric rectangle from real part −1 to 2 and imaginary part −50 to 50. The count includes multiplicities. Reflection accounts for all 84. This finite result concerns the completed cubic class factor. It neither tests arbitrary heights nor reports the independent TypeTheory job.

## 3. Can these frequencies forecast unseen signed area?

| Reading | Predictor | Correct signs | Correlation | RMS error | R² |
|---|---|---:|---:|---:|---:|
{table}

The target is S(x)/√x. The smoothed rows use the same discrete Gaussian on both sides with σ = 0.10 in natural log cutoff. The power control omits the zero waves and the tiny gamma term. The scramble keeps the same wave amplitudes and changes phases. A large raw miss occurs at log₂ x = {w[0]:.6f}, where the measurement is {w[1]:.6f} and the prediction is {w[2]:.6f}. All misses are retained in [scores.tsv](scores.tsv) and [smooth.tsv](smooth.tsv).

{extension}
The [separate continuous calculation](Forecast.md) gives a proposed uniform bound below 2 × 10⁻⁹ for σ = 0.20 with the frozen heights, and below 10⁻¹² with the refined heights. The derivation allows uncounted zeros off the line and uses an explicit small-prime correction. In the independent floating grid comparison at {a['points']} cutoffs below 2^{a['through_exclusive']}, the largest observed error is {a['frozen_frequencies_max_abs']:.3g} with the original frequencies. After refinement it is {a['refined_max_abs']:.3g}. See [bounds.log](bounds.log) for interval arithmetic and [continuous.json](continuous.json) for numerical checks. The mathematical arguments have not been formalized in Lean.

## Reproduce locally

For a quick replay run `python -I -B audit_forecast.py` with Python 3.10 or newer. This verifies all six hashes and reproduces discrete results from summaries, including both controls. It does not redo the prime scan or interval enclosures. Each row of prefixes.tsv contains the first two lines of one wordK.txt file.

For a full scan use a fresh directory. The scanner refuses to replace completed octave files. Run from wolfram/CylinderLab in the complete ERH checkout. Large generated word arrays are excluded from Git.

1. Run build.cmd with MSVC 2022 x64, then spectrum.exe 1 25. A word record is a little-endian UInt32 with prime p in the upper bits and action id in the low three bits (0 swap, 1 fixed, 2 forward, 3 reverse, 4 ramified).
2. Use Python 3.12 with NumPy. Run fit.py and predict.py before looking at the holdout. [PLAN.md](PLAN.md) and [hashes](frozen.sha256) preserve this run. Different numerical libraries and line endings can change hashes. score.py verifies the original frozen files.
3. Run spectrum.exe 25 38 on a single worker. The optional STOP file stops this scanner at a segment boundary. Resume from the first unfinished exponent. The first line of wordK.txt gives K, counts of primes, fixed, forward, reverse, swap, ramified, and total signed log weight. The second is the 128 prefix sums excluding arrivals at the cutoff. The last contains cubic interpolation deposits for continuous checks.
4. Python 3.11 with python-flint 0.9.0 runs certify.py, count.py, refine.py and bounds.py in that order. The numerical Python environment runs powers.py, score.py, continuous.py, publish.py and report.py. Use node test.cjs with Playwright and Chrome for the local interaction checks.
5. Run wolframscript -file Replay.wls from this folder in a fresh Wolfram 15 kernel to compare [DirectedEta.wl](DirectedEta.wl) with the original HTML fixtures using the existing native geometry.

The forecast replay is independent of the Wolfram full-closure experiment.
""",encoding='utf8')
