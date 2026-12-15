"""Replay the discrete holdout from the scanner's prefix sums using only Python 3.10+."""
import cmath
import hashlib
import json
import math
import statistics
from pathlib import Path

ROOT = Path(__file__).resolve().parent


def require(test, what):
    if not test:
        raise ValueError(what)


def rows(name):
    return [[float(x) for x in line.split()] for line in
            (ROOT / name).read_text().splitlines() if not line.startswith("#")]


def close(a, b):
    return math.isclose(a, b, rel_tol=1e-11, abs_tol=1e-11)


def compare(series, filename, record):
    archived = rows(filename)
    require(len(archived) == len(series) == record["n"], filename)
    for i, (row, saved) in enumerate(zip(series, archived)):
        require(len(saved) == 5 and all(map(close, row, saved)), (filename, i))
    _, y, *curves = zip(*series)
    var = statistics.pvariance(y)
    for name, z in zip(("forecast", "powers", "scramble"), curves):
        e = [abs(a-b) for a, b in zip(y, z)]
        mse = statistics.mean(d*d for d in e)
        stats = dict(rmse=math.sqrt(mse), correlation=statistics.correlation(y, z),
                     same_sign=sum(a*b > 0 for a, b in zip(y, z)),
                     max_error=max(e), r2=1-mse/var)
        for key, val in stats.items():
            require(close(val, record[name][key]), (filename, name, key))


def main():
    manifest = (ROOT / "frozen.sha256").read_text().splitlines()
    require(len(manifest) == 6, "freeze manifest")
    for line in manifest:
        digest, filename = line.split()
        require(hashlib.sha256((ROOT / filename).read_bytes()).hexdigest() == digest, filename)
    meta = json.loads((ROOT / "metrics.json").read_text())
    freq = [x for x, in rows("frequencies.txt")]
    frozen = rows("forecast.tsv")
    scan = rows("prefixes.tsv")
    require(len(freq) == 42 and len(frozen) == 1536, "training record")
    require(len(scan) == 37 and meta["upper_power"] == 38, "scan range")
    for k, row in enumerate(scan, 1):
        require(len(row) == 136 and row[0] == k and sum(row[2:7]) == row[1], k)
    for j, name in enumerate(("primes", "fixed", "forward", "reverse", "swaps", "ramified"), 1):
        require(sum(r[j] for r in scan) == meta["counts"][name], name)
    raw = []
    for i, (u, power, fit, control) in enumerate(frozen):
        k, j = divmod(i, 128)
        k += 26
        require(u == k + j/128, "cutoff")
        x = 2**u
        # Current prefix plus the part of the previous octave still in the box.
        y = (scan[k-1][8+j] + scan[k-2][7] - scan[k-2][8+j]) / math.sqrt(x)
        waves = sum((cmath.exp(1j*g*math.log(x)) * (1-2**(-.5-1j*g)) /
                     (.5+1j*g)).real for g in freq)
        require(close(fit, power + math.log((x-1)/(x/2-1))/math.sqrt(x) + 2*waves), i)
        raw.append((u, y, fit, power, control))
    compare(raw, "scores.tsv", meta["raw"])
    step = math.log(2)/128
    m = int(.6/step)
    weights = [math.exp(-.5*(j*step/.1)**2) for j in range(-m, m+1)]
    total = math.fsum(weights)
    smoothed = []
    for i in range(m, len(raw)-m):
        block = raw[i-m:i+m+1]
        smoothed.append([raw[i][0]] + [math.fsum(a*w for a, w in zip(col, weights))/total
                                       for col in list(zip(*block))[1:]])
    compare(smoothed, "smooth.tsv", meta["smoothed"])
    print(f"PASS  6 frozen files, 37 scan summaries, {len(raw)} sharp and "
          f"{len(smoothed)} smooth readings, all 3 predictors")


if __name__ == "__main__":
    main()
