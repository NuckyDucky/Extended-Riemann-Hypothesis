"""Finite regressions for the counting identities. Python 3.10+, standard library."""
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from itertools import product
from math import comb, prod

from helix_colors import divisors, patterns, reading


@lru_cache(None)
def tuples(n, factors):
    """Ordered factorizations of n into the given number of positive factors."""
    if factors == 1:
        return 1
    return sum(tuples(n//a, factors-1) for a in divisors(n))


def signed_population(d, n):
    # The last factor represents a residual color. All the multiples of
    # three in that factor must be identified, for each fixed height row.
    quiet = tuples(n//3, d+1) if n % 3 == 0 else 0
    live = tuples(n, d+2) - (tuples(n//3, d+2) if n % 3 == 0 else 0)
    return quiet, live


def check_counts():
    for d, n in product(range(5), range(1, 73)):
        ss = list(patterns(n, d))
        assert len(ss) == len(set(ss))
        quiet, live = signed_population(d, n)
        assert sum(c == 0 for _, c in ss) == quiet
        assert len(ss) == quiet + live
        if d:
            assert len(ss) == sum(sum(signed_population(d-1, t)) for t in divisors(n))
    print("360 complete enumerations at half-heights 1 through 72")


def factor(n):
    p = 2
    while p*p <= n:
        if n % p == 0:
            k = 0
            while n % p == 0:
                k += 1
                n //= p
            yield p, k
        p += 1
    if n > 1:
        yield n, 1


@lru_cache(None)
def observed(d, n):
    # Enumerate the actual grid parameters before using any count formula.
    counts = Counter((c > 0) - (c < 0) for _, c in patterns(n, d))
    return counts[1] - counts[-1], counts[0]


def check_excess():
    """Reconstruct the turn table from observations only, in increasing order."""
    checks, ties, sharp = 0, 0, 0
    for d in range(5):
        recovered = {}
        for n in range(1, 145):
            gap, _ = observed(d, n)
            quiet = {t: observed(d, 3*(n//t))[1] for t in divisors(n)}
            assert quiet[n] == 1
            recovered[n] = gap - sum(recovered[t]*q for t, q in quiet.items() if t < n)
            assert recovered[n] == (0, 1, -1)[n % 3]
            powers = list(factor(n))
            if powers == [(n, 1)]:
                assert gap - quiet[1] == recovered[n]
            if d:
                minimum = observed(d-1, 3*n)[1]
                assert minimum == tuples(n, d)
                assert minimum == prod(comb(k+d-1, d-1) for _, k in powers)
                assert gap >= minimum > 0
                assert (gap == minimum) == all(p % 3 == 2 and k == 1 for p, k in powers)
                sharp += gap == minimum
            else:
                local = lambda p, k: (1, k+1, int(k % 2 == 0))[p % 3]
                assert gap == prod(local(p, k) for p, k in powers)
                assert (gap == 0) == any(p % 3 == 2 and k % 2 for p, k in powers)
                ties += gap == 0
            checks += 1
    print(f"{checks} finite turn recoveries, {ties} base ties, {sharp} sharp bounds")


def check_bands():
    """Read one fewer axis by fixing an amplitude. Compare exact moments."""
    amplitudes = moments = 0
    for d, n in product(range(5), range(1, 145)):
        colors = Counter(c for _, c in patterns(n, d))
        for b in divisors(n):
            if d:
                lower = Counter((c > 0) - (c < 0) for _, c in patterns(n//b, d-1))
                assert (colors[2*b], colors[-2*b]) == (lower[1], lower[-1])
                assert colors[2*b] >= colors[-2*b] + int(d >= 2)
                amplitudes += 1
        for j in range(1, 6):
            actual = sum(k * c**j for c, k in colors.items())
            expected = sum(
                (2*b*(0, 1, -1)[t % 3])**j * ways
                for b in divisors(n) for t in divisors(n//b)
                for ways in [tuples(n//(b*t), d) if d else int(n == b*t)]
            )
            assert actual == expected > 0
            moments += 1
    assert sum(c**3 for _, c in patterns(10, 0)) == 6944
    assert [sum(c**j for _, c in patterns(54, 3))
            for j in [1, 2, 3]] == [656, 33152, 1763360]
    print(f"{amplitudes} amplitude pairs, {moments} positive moments")


def check_origin():
    """Keep the full pattern, changing only which sign is counted."""
    cases = flips = 0
    for d, n in product(range(5), range(1, 145)):
        heights = Counter()
        for state in patterns(n, d):
            a, b = reading(state, (0,)*d)
            heights[a-b] += 1
            flips += (a-b) * state[1] < 0
        for t in divisors(n):
            turn = (0, 1, -1)[t % 3]
            if turn:
                assert heights[2*(n//t)*turn] == tuples(t, d+1)
        assert sum(v for u, v in heights.items() if u) == sum(
            tuples(t, d+1) for t in divisors(n) if t % 3)
        cases += 1
    print(f"{cases} initial distributions, {flips} individual sign flips")
    for d, k in product(range(5), range(6)):
        raw = Counter()
        for state in patterns(2 * 3**k, d):
            a, b = reading(state, (0,)*d)
            raw[a-b] += 1
            if a != b:
                assert all(x in (1, 2) for x in state[0][:-1])
                assert state[0][-1] in (3**k, 2*3**k)
        assert raw[4*3**k] == 1 and raw[-2*3**k] == d+1
        assert sum(v for u, v in raw.items() if u) == d + 2


def check_redistribution():
    total = swapped = same = 0
    for d, n in product(range(5), range(1, 217)):
        m, k = n, 0
        while m % 3 == 0:
            m //= 3
            k += 1
        sign = (0, 1, -1)[m % 3]
        split = comb(d+k, d)
        first, later = Counter(), Counter()
        for state in patterns(n, d):
            a, b = reading(state, (0,)*d)
            first[(a > b) - (a < b)] += 1
            c = state[1]
            later[(c > 0) - (c < 0)] += 1
        for e in [-1, 1]:
            assert later[sign*e] == split * first[e]
        assert first[0] - later[0] == (split - 1) * (first[1] + first[-1])
        if d:
            assert sign * (first[1] - first[-1]) > 0
        same += sign == 1
        swapped += sign == -1
        total += 1
    print(f"{total} redistributions, {same} keep the sign order, {swapped} swap it")


@lru_cache(None)
def agreement(d, n):
    """Positive products minus negative products on the same grids."""
    counts = Counter()
    for state in patterns(n, d):
        a, b = reading(state, (0,)*d)
        value = (a-b)*state[1]
        counts[(value > 0) - (value < 0)] += 1
    return counts[1] - counts[-1], counts[1] + counts[-1]


def check_switch():
    cases = ties = reversed_cases = 0
    for d, n in product(range(6), range(1, 217)):
        m = n
        while m % 3 == 0:
            m //= 3
        margin, visible = agreement(d, n)
        assert (margin, visible) == agreement(d, m)
        assert visible == tuples(m, d+2)
        if d:
            assert margin == sum((0, 1, -1)[t % 3]*agreement(d-1, n//t)[0]
                                 for t in divisors(n))
        if d < 2:
            assert margin > 0
        if d == 2:
            assert margin == sum(observed(0, t)[0]*observed(0, m//t)[0]
                                 for t in divisors(m))
            assert (margin == 0) == any(p % 3 == 2 and k % 2 for p, k in factor(m))
            ties += margin == 0
        if d >= 2:
            assert (0, 1, -1)[m % 3]*margin >= observed(d-2, m)[0] >= 0
        if d >= 3:
            assert (0, 1, -1)[m % 3]*margin > 0
        reversed_cases += margin < 0
        cases += 1
    assert [agreement(d, 54) for d in range(1, 4)] == [(1, 3), (0, 4), (-1, 5)]
    assert agreement(2, 10) == (0, 16) and agreement(3, 10) == (1, 25)
    print(f"{cases} comparisons, {ties} two-axis ties, {reversed_cases} flip majorities")


def check_margin():
    """Compare the sharp bound with an enumeration of complete grids."""
    cases = sharp = decided_by_one = 0
    for d, n in product(range(3, 6), range(1, 217)):
        m = n
        while m % 3 == 0:
            m //= 3
        factors = list(factor(m))
        thin = all(p % 3 == 2 and k == 1 for p, k in factors)
        delta, total = agreement(d, n)
        floor = tuples(m, d-2)
        assert abs(delta) >= floor
        assert (abs(delta) == floor) == thin
        assert (abs(delta) == 1) == (thin if d == 3 else m == 1)
        if thin:
            r = len(factors)
            assert total == (d+2)**r and delta == (2-d)**r
        cases += 1
        sharp += thin
        decided_by_one += abs(delta) == 1
    assert [agreement(d, 110) for d in range(3, 6)] == [(-1, 125), (-8, 216), (-27, 343)]
    print(f"{cases} margins, {sharp} sharp, {decided_by_one} decided by one")


def check_visits():
    for d, k in product(range(5), range(6)):
        # Omission -1 keeps every prime.
        steps = [tuple(int(i != j) for i in range(d)) for j in range(-1, d)]
        ss = list(patterns(2*3**k, d))
        assert len({tuple(reading(s, q) for q in steps) for s in ss}) == len(ss)
        signs = Counter((c > 0) - (c < 0) for _, c in ss)
        b = comb(k+d, d)
        lag = comb(k+d-1, d) if k else 0
        assert signs == Counter({1: (d+1)*b, 0: (d+1)*lag, -1: b})
    print("Fixed visits and three signs in 30 dimension and height combinations")


def check_words():
    for d in range(1, 7):
        # Stars multiply the current slot by 3. Bars start the next slot.
        words = [w for w in product((1, 0), repeat=2*d) if sum(w) == d]
        pairs = [w for w in words if w[-1]]
        generated = []
        for w in pairs:
            for u in (w, tuple(1-i for i in w)):
                row = [1]
                for i in u:
                    if i:
                        row[-1] *= 3
                    else:
                        row.append(1)
                assert prod(row) == 3**d
                generated.append(((*row[:-1], 2*row[-1]), -2*row[-1]))
                for j in range(d+1):
                    q = list(row)
                    q[j] *= 2
                    generated.append((tuple(q), 2*q[-1]))
                    if u[-1]:
                        generated.append((tuple(q), 0))
        assert len(generated) == len(set(generated)) == (3*d+5)*len(pairs)
        assert set(generated) == set(patterns(2*3**d, d))
        c = comb(2*d, d)
        assert sum(s < 0 for _, s in generated) == c
        print(f"d={d}    grids={len(generated):5}    negative={c:4}    "
              f"pi reading={float(Fraction(16**d, d*c*c)):.9f}")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    check_counts()
    check_excess()
    check_bands()
    check_origin()
    check_redistribution()
    check_switch()
    check_margin()
    check_visits()
    check_words()
