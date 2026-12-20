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


def slot_state(k, v):
    from helix_colors import chi
    c, b, *x = v
    return (*x, 3**k*b*c), 2*3**k*b*chi(c)


def check_slots():
    """Compare all ordered assignments with the grids having two readable signs."""
    from helix_colors import chi, shapes
    cases = verified = 0
    for d, n in product(range(5), range(1, 121)):
        k, m = 0, n
        while m % 3 == 0:
            k, m = k+1, m//3
        direct = set()
        for state in patterns(n, d):
            a, b = reading(state, (0,)*d)
            if (a-b)*state[1]:
                direct.add(state)
        lifted = set()
        openings = Counter()
        by_scale = {}
        for v in shapes(m, d+1):
            state = slot_state(k, v)
            assert state not in lifted
            lifted.add(state)
            amplitude = 2*3**k*v[1]
            a, b = reading(state, (0,)*d)
            assert state[1] == amplitude*chi(v[0])
            assert a-b == amplitude*chi(m)*chi(v[1])
            openings[a, b] += 1
            assert by_scale.setdefault(v[1], (a, b)) == (a, b)
            for j in range(d+1):
                swap = v[:j]+(v[j+1], v[j])+v[j+2:]
                assert slot_state(k, swap) in direct
            verified += 1
        assert direct == lifted
        assert len(openings) == len(by_scale) == len(divisors(m))
        assert all(openings[pair] == tuples(m//t, d+1) for t, pair in by_scale.items())
        cases += 1
    before, after = slot_state(0, (2, 5, 11, 1, 1)), slot_state(0, (1, 5, 11, 2, 1))
    assert reading(before, (0, 0, 0)) == reading(after, (0, 0, 0)) == (80, 70)
    assert before[1] == -10 and after[1] == 10
    # Independent integer discriminant counts for both openings and the next tripling.
    from helix_corners import counts
    for state, u, tail in ((before, 1, 13), (after, 3, 1)):
        residual = 59**4*tail
        a, b = counts(residual)
        assert a-b == state[1]
        start = 2**10*u*residual
        for j in (0, 1):
            assert counts(start*3**j) == reading(state, (0, j, 0))
    print(f"{verified} distinct readable grids in {cases} slot comparisons")


def check_faces():
    """Check the size of each fiber from the opening and one height per axis."""
    from helix_colors import shapes
    from math import prod
    classes = samples = 0
    for d, m in product(range(5), range(1, 61)):
        if m % 3 == 0:
            continue
        k = m % 4
        states = {v: slot_state(k, v) for v in shapes(m, d+1)}
        for mask in range(1 << d):
            axes = [i for i in range(d) if mask >> i & 1]
            groups = Counter()
            records = {}
            offset = tuple((m+i) % 7+1 if i in axes else 0 for i in range(d))
            for v, state in states.items():
                start = reading(state, (0,)*d)
                heights = []
                for i in axes:
                    a, b = reading(state, tuple(int(j == i) for j in range(d)))
                    heights.append(a+2*b)
                    assert (a+2*b-2*3**k*m)*v[i+2] == 2*3**k*m
                key = start, tuple(heights)
                free = m//(v[1]*prod(v[i+2] for i in axes))
                record = free, reading(state, offset)
                assert records.setdefault(key, record) == record
                groups[key] += 1
                samples += 1
            assert all(size == tuples(records[key][0], d+1-len(axes))
                       for key, size in groups.items())
            classes += len(groups)
    print(f"{samples} face restrictions in {classes} classes")


def check_single_count():
    """Minimal total degree for a single pair at height 220, including nonturn offsets."""
    from itertools import permutations
    from helix_colors import shapes
    states = [slot_state(0, v) for v in shapes(110, 4)]
    assert len(set(states)) == len(states) == 125
    opening = {v: reading(v, (0, 0, 0)) for v in states}
    winners, with_start = set(), set()
    tested = 0
    for k in range(37):
        for i in range(k+1):
            for j in range(k-i+1):
                step = (i, j, k-i-j)
                tested += 1
                pairs = set()
                for v in states:
                    pair = reading(v, step)
                    if pair in pairs:
                        break
                    pairs.add(pair)
                else:
                    winners.add(step)
                    assert all(len({p[t] for p in pairs}) == 125 for t in range(2))
                if k <= 19 and len({(opening[v], reading(v, step)) for v in states}) == 125:
                    with_start.add(step)
    assert tested == comb(39, 3) == 9139
    assert winners == set(permutations((21, 12, 3)))
    assert with_start == set(permutations((12, 4, 3)))
    # At the six winning 36-step offsets, either individual count works.
    for z in winners:
        assert all(a-b == opening[v][0]-opening[v][1]
                   for v in states for a, b in [reading(v, z)])
    print(f"{tested} offsets tested, {len(winners)} shortest single-count choices")


def check_blind():
    """Compare both ellipse labels at twice the height and test the two return probes."""
    from helix_colors import shapes
    from helix_corners import counts
    from itertools import permutations

    def labels(v):
        c, b, *x = v
        return (c, 2*b, *x), (2*c, b, *x)

    tested = 0
    for d, m in product(range(5), range(1, 121)):
        if m % 3 == 0:
            continue
        k = m % 4
        slots = list(shapes(m, d+1))
        lifted = Counter(w for v in slots for w in labels(v))
        expected = tuples(m//2, d+2) if m % 2 == 0 else 0
        assert Counter(lifted.values()) == Counter({1: 2*(len(slots)-expected), 2: expected})
        for v in slots:
            u, w = labels(v)
            grids = [slot_state(k, s) for s in (v, u, w)]
            for j in ((0,)*d, (3,)*d, tuple(range(1, d+1))):
                (a, b), r, s = (reading(g, j) for g in grids)
                assert r == (2*a, 2*b) and s == (2*b, a+b)
            tested += 1
    # Compare the class of each reading with its lifted slot assignment.
    grids = {v: slot_state(0, v) for v in shapes(110, 4)}
    for j in permutations((21, 12, 3)):
        readings = {}
        for v, g in grids.items():
            for key, value in zip(labels(v), reading(g, j), strict=True):
                assert readings.setdefault(value, key) == key
        assert len(readings) == len(set(readings.values())) == 225

    def gap(n):
        return counts(13*n)[0] - counts(59*n)[1]

    for n in range(1, 161):
        if n % 13 and n % 59:
            a, b = counts(n)
            assert (gap(n), gap(13*n), gap(59*n)) == (0, -a, b)
    assert counts(6*468) == (20, 22) and counts(6*2124) == (24, 20)
    for factor, left, right in ((1, 12, 12), (13, 18, 24), (59, 24, 18)):
        assert counts(factor*468) == (left, left) and counts(factor*2124) == (right, right)
    assert (gap(13*36), gap(59*36)) == (-6, 6)
    print(f"{tested} grids lifted, 225 unlabelled traces at height 220, both return probes checked")


def check_adaptive():
    """Check the actual scalar visits, including the starts with equal counts."""
    from helix_colors import chi
    from helix_corners import counts
    from itertools import combinations

    def visit(pattern, side, j):
        return reading(pattern, j)[side]

    def blind_patterns(n):
        # At fixed n, distinct functions have distinct axis factors or signed coefficients.
        for row, residual in patterns(n, 3):
            for side, factor in enumerate((2, -1)):
                yield (row, factor*residual), (row, residual), side

    def rotated(j):
        return j, (j[2], j[0], j[1]), (j[1], j[2], j[0])

    def cover_number(keys):
        # Exhaustive lower check over phase lists, independent of the slice argument.
        triples = sorted({tuple(x % 3 for x in row[:-1]) for row, _ in keys})
        full = (1 << len(triples))-1
        masks = [sum(1 << i for i, x in enumerate(triples)
                     if all((a+b) % 3 for a, b in zip(x, e, strict=True)))
                 for e in product(range(3), repeat=3)]
        for k in range(1, 6):
            for cover in combinations(masks, k):
                seen = 0
                for mask in cover:
                    seen |= mask
                if seen == full:
                    return k
        raise AssertionError("no five-phase cover")

    cases = (
        (110, (3, 12, 21), [(3, 12, 21)], 225, 225),
        (330, (12, 27, 42), [(12, 27, 42), *rotated((9, 42, 19))], 964, 481),
        (990, (42, 51, 57), [(42, 51, 57), *rotated((21, 16, 58)), (8, 23, 68)],
         2506, 865),
    )
    for n, first, fixed, size, first_size in cases:
        actions, answers, tuples_seen, values = {}, {}, {}, {}
        for key, pattern, side in blind_patterns(n):
            row, signed = key
            x, y, z, rest = row
            start = visit(pattern, side, first)
            assert 3*start == (2*rest*prod(a+b for a, b in zip((x, y, z), first, strict=True))
                               + signed*chi(x*y*z))
            action = tuple(int(a % 3 == 0) for a in (x, y, z))
            assert actions.setdefault(start, action) == action
            final = start, visit(pattern, side, actions[start])
            probes = tuple(visit(pattern, side, j) for j in fixed)
            assert answers.setdefault(final, key) == key
            assert tuples_seen.setdefault(probes, key) == key
            assert values.setdefault(key, (final, probes)) == (final, probes)
        assert len(answers) == len(values) == len(tuples_seen) == size
        assert len(actions) == first_size
        assert cover_number(values) == len(fixed)
        print(f"height {2*n}: {size} traces, {first_size} first values, "
              f"{len(fixed)} fixed visits, at most two adaptive visits")

    for p, expected in ((13, (292, 294)), (59, (296, 292))):
        start = 2**10 * 3**4 * 29**2 * p
        assert counts(start) == (220, 220)
        assert counts(29*start) == expected
        state = ((11, 5, 3, 2), -2 if p == 13 else 4)
        assert reading(state, (12, 27, 42)) == (44160, 44160)
        assert reading(state, (0, 0, 1)) == expected


def check_forward():
    """Every nontrivial group splits at its least forward step."""
    from collections import defaultdict
    tested = 0
    for n, first in ((110, (3, 12, 21)), (330, (12, 27, 42)), (990, (42, 51, 57))):
        groups = defaultdict(dict)
        for row, c in patterns(n, 3):
            for side, mult in enumerate((2, -1)):
                initial = reading((row, c), first)[side]
                groups[initial][row, mult*c] = (row, c, side)
        for group in groups.values():
            x = next(iter(group))[0][:-1]
            shortest = tuple(int(a % 3 == 0) for a in x)
            assert all(row[:-1] == x for row, _ in group)
            for k in product(range(2), repeat=3):
                j = tuple(a+b for a, b in zip(first, k, strict=True))
                answers = {reading((row, c), j)[side] for row, c, side in group.values()}
                visible = all((a+b) % 3 for a, b in zip(x, j, strict=True))
                assert len(answers) == (len(group) if visible else 1)
                if visible:
                    assert all(a <= b for a, b in zip(shortest, k, strict=True))
                if k == shortest:
                    assert len(answers) == len(group)
                tested += len(group)
    assert tested == 29560
    assert reading(((11, 5, 3, 2), -2), (12, 27, 43)) == (45140, 45142)
    assert reading(((11, 5, 3, 2), 4), (12, 27, 43)) == (45144, 45140)
    print(f"{tested} forward counts checked across eight binary increments")


def check_phase_cost():
    """Count by ordered divisors first, then solve the 27-phase covering problem."""
    from itertools import combinations
    from helix_colors import shapes

    def supply(n):
        k = s = 0
        p = 2
        while p*p <= n:
            while n % p == 0:
                n //= p
                k += p == 3
                s += p % 3 == 2
            p += 1
        return k + (n == 3), s + (n % 3 == 2)

    def full(d, k, s):
        return {u for u in product(range(3), repeat=d)
                if u.count(0) <= k and u.count(2) <= s}

    def exact(points):
        rows = []
        for e in product(range(3), repeat=3):
            rows.append(sum(1 << i for i, u in enumerate(points)
                            if all((a+b) % 3 for a, b in zip(u, e, strict=True))))
        goal = (1 << len(points)) - 1
        for m in range(1, 6):
            for group in combinations(rows, m):
                covered = 0
                for mask in group:
                    covered |= mask
                if covered == goal:
                    return m
        raise AssertionError(points)

    table = {}
    for n in range(1, 1001):
        k, s = supply(n)
        for d in (range(1, 6) if n <= 120 else (3,)):
            pts = {tuple(a % 3 for a in x[:-1]) for x in shapes(n, d)}
            assert pts == full(d, k, s)
            key = min(k, 3), min(s, 3)
            if d == 3 and key not in table:
                table[key] = exact(sorted(pts))
    matrix = tuple(tuple(table[k, s] for s in range(4)) for k in range(4))
    assert matrix == ((1, 1, 1, 1), (1, 3, 3, 4), (1, 3, 5, 5), (1, 4, 5, 5))
    print("Half-heights 1 to 1000 and all 16 fixed costs checked.")


def check_axis_capacity():
    """Balanced sets of visits separate all ordered pairs of axes."""
    from itertools import combinations
    from helix_colors import shapes

    for m in range(2, 11):
        words = [sum(1 << a for a in s) for s in combinations(range(m), m//2)]
        full = (1 << m) - 1
        assert len(set(words)) == len(words) == comb(m, m//2)
        assert all(0 < x < full for x in words)
        assert all(x & ~y for x in words for y in words if x != y)
        # Check the actual attainable patterns at half-height six
        # for the first five complete layers.
        if m <= 6:
            d = len(words)
            seen = set()
            for factors in shapes(6, d):
                visits = full
                u = tuple(a % 3 for a in factors[:-1])
                for a, word in zip(u, words, strict=True):
                    if a == 0:
                        visits &= word
                    elif a == 2:
                        visits &= full ^ word
                assert visits
                seen.add(u)
            assert len(seen) == 1 + 2*d + d*(d-1)
    print("All ordered pairs checked for 2 to 10 visits, up to 252 axes.")


def check_bar_sets():
    """Read a label from actual paired counts, then test the unshifted visits."""
    from itertools import combinations

    def mass(pair):
        return pair[0]+2*pair[1]

    def labels(d, k):
        seen = {}
        for row, a in patterns(2*3**k, d):
            if a >= 0:
                continue
            h = mass(reading((row, a), (0,)*d))
            assert h == 4*3**k
            pos = []
            stars = 0
            for i in range(d):
                unit = tuple(int(i == j) for j in range(d))
                rise = mass(reading((row, a), unit))-h
                x, r = divmod(h, rise)
                assert x == row[i] and r == 0
                while x % 3 == 0:
                    x //= 3
                    stars += 1
                assert x == 1
                pos.append(i+1+stars)
            assert tuple(pos) not in seen and a == -2*3**(k-stars)
            seen[tuple(pos)] = (row, a)
        assert set(seen) == set(combinations(range(1, d+k+1), d))
        return seen

    for d, k in product(range(1, 5), range(6)):
        labels(d, k)
    layer = labels(3, 3)
    assert layer[2, 3, 6] == ((3, 1, 9, 2), -2)
    assert layer[1, 3, 5] == ((1, 3, 3, 6), -6)
    order = sorted(layer)
    plan = [tuple(int(i in s) for s in order) for i in range(1, 7)]
    assert all(sum(q) == 10 for q in plan)
    x = tuple(3 if s == (2, 3, 6) else 2 if s == (1, 3, 5) else 1 for s in order)
    assert [reading((x+(1,), 2), q) for q in plan] == [
        (3072, 3072), (2732, 2730), (2048, 2048),
        (4096, 4096), (3072, 3072), (2732, 2730)]
    # The row and signed coefficient identify an entire function.
    by_answer = {}
    for row, a in patterns(6, 20):
        for side, scale in enumerate((2, -1)):
            signature = tuple(reading((row, a), q)[side] for q in plan)
            key = row, scale*a
            assert by_answer.setdefault(signature, key) == key
    assert len(by_answer) == len(set(by_answer.values())) == 924
    alphabet = {v for signature in by_answer for v in signature}
    assert len(alphabet) == 11
    print("24 bar layers and 924 scalar functions checked with six binary visits.")


def decode_binary(plan, counts):
    """Recover the factors and signed trace coefficient for valid height-12 counts."""
    assert plan and len(plan) == len(counts)
    d = len(plan[0])
    columns = [tuple(e[i] for e in plan) for i in range(d)]
    assert len(set(columns)) == d and all(any(c) for c in columns)
    products = []
    for e, n in zip(plan, counts):
        assert len(e) == d and set(e) <= {0, 1} and sum(e) >= 4
        R = 2**sum(e)
        bands = ((1, 12), (2, 9), (3, 8), (6, 7), (6, 6))
        candidates = {p for p, b in bands
                      if abs(3*n - R*b)*p <= (0 if p == 2 else 24)}
        assert len(candidates) == 1
        products.append(candidates.pop())
    x = [1]*d
    for p in (2, 3):
        hits = tuple(int(v % p == 0) for v in products)
        if any(hits):
            x[columns.index(hits)] *= p
    a = 12//prod(x)
    assert 6 % prod(x) == 0
    signed = set()
    for e, n in zip(plan, counts):
        shifted = prod(t + bit for t, bit in zip(x, e))
        color = (0, 1, -1)[shifted % 3]
        residual = 3*n - a*shifted
        if color:
            signed.add(color*residual)
        else:
            assert residual == 0
    assert len(signed) == 1
    return tuple(x) + (6//prod(x),), signed.pop()


def check_binary_decoder():
    """Recover each function directly from counts, without a lookup of traces."""
    from itertools import combinations

    for visits, expected in ((5, 264), (6, 924), (7, 2664)):
        labels = list(combinations(range(visits), visits//2))
        plan = [tuple(int(l in a) for a in labels) for l in range(visits)]
        recovered = set()
        for row, c in patterns(6, len(labels)):
            for side, scale in enumerate((2, -1)):
                out = tuple(reading((row, c), e)[side] for e in plan)
                key = decode_binary(plan, out)
                assert key == (row, scale*c)
                recovered.add(key)
        assert len(recovered) == expected
    print("Binary decoder verified on 10, 20 and 35 axes at height 12.")


def check_two_turns():
    """Four readings at height 12, six axes and one hidden ellipse."""
    from itertools import combinations, combinations_with_replacement

    labels = list(combinations(range(4), 2))
    base = [tuple(int(i in a) for a in labels) for i in range(4)]
    rules = {}
    for row, c in patterns(6, 6):
        for side, scale in enumerate((2, -1)):
            rules[row, scale*c] = row, c, side
    assert len(rules) == 112

    @lru_cache(None)
    def column(e):
        return tuple(reading((row, c), e)[side] for row, c, side in rules.values())

    def count(cells):
        plan = [tuple(bit + 3*cells.count(6*i+j) for j, bit in enumerate(e))
                for i, e in enumerate(base)]
        return len(set(zip(*(column(e) for e in plan))))

    for turns, best, full in ((0, 100, 0), (1, 108, 0), (2, 112, 60)):
        scores = [count(cells) for cells in
                  combinations_with_replacement(range(24), turns)]
        assert max(scores) == best and scores.count(112) == full
    assert count((0, 11)) == 112
    print("Four visits on six axes, maxima 100, 108, 112. 60 optimal additions.")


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
    check_slots()
    check_faces()
    check_single_count()
    check_blind()
    check_adaptive()
    check_forward()
    check_phase_cost()
    check_axis_capacity()
    check_bar_sets()
    check_binary_decoder()
    check_two_turns()
    check_visits()
    check_words()
