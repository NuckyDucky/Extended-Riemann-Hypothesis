"""Floating-point comparison of prime-address costs for one complex probe.

Run with Python -B and NumPy, assertions enabled. Only ProbeTest.json is written.
"""
from __future__ import annotations

import cmath
import csv
import hashlib
import itertools
import json
import math
from pathlib import Path

import numpy as np

ROOT = Path(__file__).resolve().parent
LIMIT = 2**20
PINS = {
    "primes.csv": "ec0fb384d6af4d79c3c1c4d4b22319d39a1a42b999fa32eaffa9f655189ea242",
    "tau-1048576.txt": "a90801dbcb7bdc673714ef6a913c6166df9879f12eccfd4bbcf051b0c4049db0",
    "Transport.py": "1f4b2f362b94d6edf9a732d491c3675672b4a1c78717336dea62395abd0a2c85",
    "EnergyTest.json": "459ad94beebd273c024a4421d6ed8b0db5c279bce43b2c6b2d406f0c3d6794d3",
    "audit.json": "492a0aa92f32fd25d1b9c5f63594398c17f3db315bbf8714aa08f603e1674a22",
}


def sha(name):
    return hashlib.sha256((ROOT / name).read_bytes()).hexdigest()


def inputs():
    for name, digest in PINS.items():
        assert sha(name) == digest, name
    from Transport import old_turn

    audit = json.loads((ROOT / "audit.json").read_text())
    energy = json.loads((ROOT / "EnergyTest.json").read_text())
    assert audit["N"] == LIMIT and audit["sha256"] == PINS["tau-1048576.txt"]
    assert energy["inputSHA256"] == PINS["primes.csv"]
    sieve = bytearray([1]) * (LIMIT + 1)
    for i in range(2, math.isqrt(LIMIT) + 1):
        if sieve[i]:
            sieve[i*i::i] = bytes(1 + (LIMIT - i*i)//i)
    primes = [p for p in range(2, LIMIT + 1) if sieve[p]]
    assert len(primes) == audit["primes"]
    with (ROOT / "tau-1048576.txt").open() as stream:
        tau = list(map(int, stream))
    assert len(tau) == LIMIT + 1
    table = []
    with (ROOT / "primes.csv").open(newline="") as stream:
        data = csv.reader(stream)
        assert next(data) == ["p", "tau", "sexticTrace", "sexticDet"]
        for prime, row in zip(primes, data, strict=True):
            p, t, tr, det = map(int, row)
            assert p == prime and tau[p] == t
            if p != 23:
                turn = old_turn(p)
                cls = -1 if turn == 9 % p else (2 if turn == 0 else 0)
                assert tr == cls and tr % 23 == t % 23
            table.append((p, math.log(p), 0 if p == 23 else -tr, t))
    assert table[-1][1] > 1.5 * 9
    return table, {d["N"]: d for d in energy["data"]}


def spline(n, y):
    """Centered truncated-power formula evaluated from the nearer endpoint."""
    u = min(y - n / 2, 1.5*n - y)
    return math.fsum((-1)**j * math.comb(n, j) * (u-j)**(n-1)
                     for j in range(math.floor(u)+1)) / math.factorial(n-1)


def spline_check(n, y):
    """Independent positive de Boor recursion for a sum of unit uniforms."""
    x = y - n/2
    values = [float(j <= x < j+1) for j in range(n)]
    for r in range(2, n+1):
        for j in range(n-r+1):
            v = x-j
            values[j] = (v*values[j] + (r-v)*values[j+1])/(r-1)
    return values[0]


def trace_data(table, n, family):
    out = []
    for p, y, cubic, tau in table:
        if y <= n/2:
            continue
        if y >= 1.5*n:
            break
        if family == "cubic":
            a = cubic / math.sqrt(p)
        else:
            a = tau * (tau*tau - p**11) / p**17
        if a:
            out.append((p, y, a*y*spline(n, y), a*y*spline_check(n, y)))
    return out


def energy_checks(atoms, n, t):
    # Integral of the stepwise squared prefix, and a separate running kernel.
    prefix = kernel_prefix = 0.0
    pieces, diagonal, probe, other = [], [], [], []
    last = 1
    for p, y, a, b in atoms:
        pieces.append((1/last**2 - 1/p**2)*prefix**2)
        prefix += a*p
        kernel_prefix *= last/p
        diagonal.append(b*(b + 2*kernel_prefix))
        kernel_prefix += b
        last = p
        probe.append(a*cmath.exp(-1j*t*y))
        other.append(b*cmath.exp(-1j*t*(y-n)))
    pieces.append((prefix/last)**2)
    energy = math.fsum(pieces)
    D = complex(math.fsum(z.real for z in probe), math.fsum(z.imag for z in probe))
    D2 = sum(other) * cmath.exp(-1j*t*n)
    errors = dict(energy=abs(energy-math.fsum(diagonal)), probe=abs(D-D2),
                  atom=max(abs(a-b) for _, _, a, b in atoms))
    assert max(errors.values()) < 1e-10, errors
    return energy, D, errors


def gain(p, q, t):
    """Capacity gain from a positive gap between neighboring ordered primes."""
    r = p/q
    return ((1-r)**2 + 4*r*math.sin(0.5*t*math.log(q/p))**2)/(1-r*r)


def capacity(primes, t):
    return 1 + math.fsum(gain(p, q, t) for p, q in itertools.pairwise(primes))


def all_optima(primes, t, limit):
    """All optimal budgets via DP. Column j is a path ending at prime j."""
    count = len(primes)
    limit = min(limit, count)
    p = np.asarray(primes, dtype=float)
    best = np.full((limit, count), -np.inf)
    best[0] = 1
    prev = np.full((limit, count), -1, dtype=np.int32)
    for j in range(1, count):
        r = p[:j] / p[j]
        g = ((1-r)**2 + 4*r*np.sin(0.5*t*np.log(r))**2) / (1-r*r)
        height = min(j, limit-1)
        candidates = best[:height, :j] + g
        back = np.argmax(candidates, axis=1)
        prev[1:height+1, j] = back
        best[1:height+1, j] = candidates[np.arange(height), back]
    for b in range(1, limit+1):
        j = int(np.argmax(best[b-1]))
        target = float(best[b-1, j])
        path = []
        for h in reversed(range(b)):
            path.append(primes[j])
            j = int(prev[h, j])
        path.reverse()
        assert abs(target-capacity(path, t)) < 1e-10
        yield path


def greedy(primes, t, size):
    chosen = [primes[0]]
    yield list(chosen)
    for _ in range(1, size):
        i = 0
        score = -math.inf
        for p in primes:
            if i < len(chosen) and p == chosen[i]:
                i += 1
                continue
            inc = gain(chosen[i-1], p, t)
            if i < len(chosen):
                inc += gain(p, chosen[i], t)-gain(chosen[i-1], chosen[i], t)
            if inc > score:
                score = inc
                candidate = p
        chosen.append(candidate)
        chosen.sort()
        yield list(chosen)


def reproduce(path, t, D):
    # Independently solve the finite Gram system and check the complex probe.
    p = np.asarray(path, dtype=float)
    K = np.minimum.outer(p, p)/np.maximum.outer(p, p)
    v = np.exp(1j*t*np.log(p))
    dual = np.linalg.solve(K, v)
    alpha = capacity(path, t)
    energy = abs(D)**2/alpha
    weights = dual*D/alpha
    err = max(abs(np.vdot(v, dual)-alpha), abs(np.vdot(v, weights)-D),
              abs(np.vdot(weights, K@weights)-energy))
    assert err < 1e-9, err
    return float(err)


def window(table, ref, family, n):
    M = 1 << (n.bit_length()-1)
    u = (n-M + 0.5)/M
    t = math.log(u/(1-u))
    atoms = trace_data(table, n, family)
    primes = [p for p, _, _, _ in atoms]
    E, D, errors = energy_checks(atoms, n, t)
    if family == "delta_pair":
        assert len(primes) == ref[n]["primeCount"] and primes[-1] == ref[n]["last"]
        errors["EnergyTest"] = abs(E - ref[n]["energy"])
        assert errors["EnergyTest"] < 1e-10
    continuous = 1 + (1+t*t)*n/2
    full = capacity(primes, t)
    assert 1 <= full <= continuous + 1e-9 and abs(D)**2/full <= E + 1e-10
    row = dict(N=n, M=M, u=u, t=t, atoms=len(atoms),
               first=primes[0], last=primes[-1], original=E, D=[D.real, D.imag],
               c=abs(D), continuous=abs(D)**2/continuous,
               all_addresses=abs(D)**2/full, checks=errors)
    if M > 4:
        return row
    limit = min(4*M+1, len(primes))
    paths = list(all_optima(primes, t, limit))
    curves = []
    for b, (path, nested) in enumerate(zip(paths, greedy(primes, t, limit), strict=True), 1):
        alpha = capacity(path, t)
        g = capacity(nested, t)
        assert 1 <= g <= alpha+1e-10 and alpha <= full+1e-9
        if n <= 3 and b <= 3:
            brute = max(capacity(cand, t) for cand in itertools.combinations(primes, b))
            assert abs(alpha-brute) < 1e-10
        curves.append(dict(b=b, primes=path, capacity=alpha, price=abs(D)**2/alpha,
                           residual=reproduce(path, t, D),
                           nested_primes=nested, nested_price=abs(D)**2/g))
    assert all(q["price"]<=p["price"]+1e-10 for p, q in itertools.pairwise(curves))
    row["curve"] = curves
    return row


def bill(rows, ask):
    b = [min(r["atoms"], x) for r, x in zip(rows, ask, strict=True)]
    cost = [r["curve"][i-1] for r, i in zip(rows, b, strict=True)]
    return dict(requested=ask, b=b, extras=sum(b)-len(b), prices=[c["price"] for c in cost],
                total=math.fsum(c["price"] for c in cost),
                nested=math.fsum(c["nested_price"] for c in cost))


def offline(rows, K):
    # Optimal retrospective allocation of K extras over the already observed rows.
    dp = {0: (0., [])}
    for r in rows:
        current = {}
        for spent, (old, path) in dp.items():
            for point in r["curve"]:
                s = spent+point["b"]-1
                if s > K:
                    break
                pair = old+point["price"], path+[point["b"]]
                if s not in current or pair < current[s]:
                    current[s] = pair
        dp = current
    return bill(rows, min(dp.values())[1])


def equal_spend(rows, extras):
    assert extras <= sum(r["atoms"]-1 for r in rows)
    ask = [1]*len(rows)
    for j in itertools.cycle(range(len(rows))):
        if sum(ask) == len(rows)+extras:
            break
        if ask[j] < rows[j]["atoms"]:
            ask[j] += 1
    return bill(rows, ask)


def increment_rule(rows, K):
    online = bill(rows, [1+math.floor((K+1)*r["delta_f"]) for r in rows])
    assert sum(online["requested"]) <= len(rows)+K
    return online


def allocate(rows, K):
    M = len(rows)
    assert M == rows[0]["M"] and K % M == 0
    equal = bill(rows, [1+K//M]*M)
    online = increment_rule(rows, K)
    # Pay differences of cumulative floors. Any capacity shortfall is carried
    # forward. The last window is known in advance and spends what remains.
    spent = 0
    floors = []
    requested = []
    for j, r in enumerate(rows):
        floors.append(math.floor((K+1)*r["S"]/(math.sqrt(M)+r["S"])))
        target = K if j == M-1 else floors[-1]
        requested.append(1+target-spent)
        spent += min(target-spent, r["atoms"]-1)
    cumulative = bill(rows, requested)
    equal_full = equal_spend(rows, K)
    assert cumulative["extras"] == spent == K == equal_full["extras"]
    # Separate ex-post equal comparison with exactly the same realized spend.
    same = equal_spend(rows, online["extras"])
    best = offline(rows, K)
    assert best["extras"] == K
    assert best["total"] <= min(x["total"] for x in
        (equal, online, same, cumulative, equal_full)) + 1e-10
    return dict(K=K, equal=equal, online=online, equal_at_online_spend=same, offline=best,
                cumulative_floors=floors, cumulative=cumulative, equal_full=equal_full)


def run():
    data, ref = inputs()
    result = dict(method="Floating diagnostics only. Complex reweighting preserves one probe.",
                  input_hashes=PINS, source=sha("ProbeTest.py"), numpy=np.__version__,
                  prime_limit=LIMIT, prime_count=len(data), blocks=[])
    for family in ("cubic", "delta_pair"):
        for M in (2, 4, 8):
            rows = [window(data, ref, family, n) for n in range(M, min(2*M, 10))]
            S = 0.
            for row in rows:
                old = S
                S += row["c"]
                row["S"] = S
                row["delta_f"] = math.sqrt(M)*row["c"]/((math.sqrt(M)+S)*(math.sqrt(M)+old))
            totals = {k: math.fsum(r[k] for r in rows)
                      for k in ("original", "continuous", "all_addresses", "c", "delta_f")}
            assert abs(totals["delta_f"] - S/(math.sqrt(M)+S)) < 1e-13
            block = dict(family=family, M=M, complete=len(rows)==M, windows=rows, totals=totals)
            if block["complete"]:
                block["budgets"] = [allocate(rows, M*k) for k in (1, 2, 4)]
                for item in block["budgets"]:
                    print(family, M, item["K"], *[(item[k]["b"], item[k]["total"])
                          for k in ("equal_full", "cumulative", "offline")])
                if M == 4 and family == "delta_pair":
                    example = increment_rule(rows, 10)
                    block["matched_example"] = dict(K=10, online=example,
                        equal_at_online_spend=equal_spend(rows, example["extras"]))
            result["blocks"].append(block)
    output = ROOT / "ProbeTest.json"
    output.write_text(json.dumps(result, indent=2, allow_nan=False)+"\n", encoding="utf-8")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    run()
