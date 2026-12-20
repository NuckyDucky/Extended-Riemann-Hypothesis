"""Three observations of the prime helix. Uses only Python's standard library."""
from itertools import combinations, product
from math import prod

from helix_corners import counts, turns


def channels(pair):
    a, b = pair
    return a + 2*b, a - b


def pair(h, s):
    assert (h-s) % 3 == 0
    return (h+2*s)//3, (h-s)//3


def predict(h, r, s, k):
    if not h or not any(r):
        return pair(h, s)
    e = [h//u-1 for u in r]
    base_m = h // prod(v+1 for v in e)
    base_d = s * (-1)**sum(v % 3 == 1 for v in e)
    z = [v+t for v, t in zip(e, k, strict=True)]
    return pair(base_m*prod(v+1 for v in z), base_d*prod((1, -1, 0)[v % 3] for v in z))


def probe(d, read):
    """The decoder is given a dimension and an oracle, no start or prime factors."""
    h = read((0,)*d, 0)
    b = h+1
    t = 3*b**d
    y = read(tuple(t*b**i for i in range(d)), 0)
    assert (y-h) % t == 0
    r = tuple((y-h)//t//b**i % b for i in range(d))
    step = tuple(int(u != 0 and (h//u-1) % 3 == 2) for u in r)
    s = read(step, 1)
    return h, r, s


def grid(ps, n):
    """Compute distant heights by the proved product rule. Do not expand huge levels."""
    if n == 0:
        return lambda k: (3, 0)
    e = []
    for p in ps:
        v = 0
        while n % p == 0:
            n //= p
            v += 1
        e.append(v)
    m, s = channels(counts(n))

    def get(k):
        w = [a+b for a, b in zip(e, k, strict=True)]
        return m*prod(v+1 for v in w), s*prod((1, -1, 0)[v % 3] for v in w)
    return get


def painted(ps, h, read):
    """Work modulo t B^d to avoid materializing K. Return the recovered digits."""
    b = ps[0]
    while b <= h:
        b *= ps[0]
    d = len(ps)
    t = 3*b**d
    jump = tuple(t*b**i for i in range(d))
    modulus = t*b**d
    k = prod(pow(p, j, modulus) for p, j in zip(ps, jump, strict=True)) % modulus
    assert k % b**d == 0
    y = read(jump)[0]
    z = read(tuple(2*j for j in jump))[0]
    # Negative twice the signed area on multipliers 1, K, K^2.
    c = ((k-1)*(k*(y-h) - (z-y))) % modulus
    assert c % t == 0
    return tuple(c//t//b**i % b for i in range(d))


def direct_checks():
    predictions = 0
    areas = 0
    for ps in [(), (2,), (2, 3), (2, 3, 29)]:
        d = len(ps)
        for n in range(-1, 129):
            get = grid(ps, n)
            visits = []

            def read(k, which):
                visits.append((k, which))
                return get(k)[which]

            h, r, s = probe(d, read)
            assert len(visits) == 3
            assert get(visits[1][0])[1] == get((0,)*d)[1]
            assert r == tuple(channels(counts(p*n))[0]-h for p in ps)
            if ps:
                assert r == painted(ps, h, get)
                areas += 1
            for k in product(range(3), repeat=d):
                assert predict(h, r, s, k) == counts(n*turns(ps, k))
                predictions += 1
    return predictions, areas


def profiles(h, d):
    """Overestimate possible starts by allowing every positive residual mass."""
    if not d:
        yield h, ()
        return
    for x in range(1, h+1):
        if not h % x:
            for m, a in profiles(h//x, d-1):
                yield m, (x, *a)


def level(m, a, k):
    return m*prod(x+t for x, t in zip(a, k, strict=True))


def short_steps():
    rows = list(profiles(108, 3))
    assert len(rows) == len(set(rows)) == 200
    unit = (1, 1, 1)
    assert [v for v in rows if level(*v, unit) == 256] == [(4, (3, 3, 3))]
    answers = []
    for n in (393588, 1786284):
        assert counts(n) == (36, 36)
        ans = counts(174*n)
        assert channels(ans)[0] == 256
        answers.append(ans)
    assert answers == [(84, 86), (88, 84)]
    # A zero or repeated offset cannot distinguish one exceptional coordinate.
    # It suffices to check sorted triples by permutation symmetry.
    for bound in range(3, 14):
        for j, l in combinations(range(1, bound), 2):
            k = (3*j, 3*l, 3*bound)
            if len({level(*v, k) for v in rows}) == len(rows):
                assert k == (24, 30, 39)
                return k, level(4, (3, 3, 3), k), answers
    raise AssertionError("missing separating triple")


def multipliers(bound):
    """Enumerate positive, distinct offsets by their actual multiplier in the cube."""
    items = []
    for a in range(1, bound.bit_length()):
        for b in range(1, bound.bit_length()):
            if 2**a*3**b > bound:
                break
            for c in range(1, bound.bit_length()):
                K = 2**a*3**b*29**c
                if K > bound:
                    break
                if len({a, b, c}) == 3:
                    items.append((K, (a, b, c)))
    return sorted(items)


def triangle_search():
    rows = list(profiles(108, 3))
    # Repeated coordinates admit a swap. Zero coordinates can trade a
    # factor of two against m. Neither can identify all 200 profiles.
    small = multipliers(902016)
    for K, k in small:
        y = [level(*row, k) for row in rows]
        z = [level(*row, tuple(2*i for i in k)) for row in rows]
        signed = [(K-1)*(K*(Y-108)-(Z-Y)) for Y, Z in zip(y, z, strict=True)]
        if len(set(signed)) == len(rows):
            break
    else:
        raise AssertionError("no separating triangle")
    assert (K, k, len(small)) == (902016, (7, 5, 1), 49)
    bound = 108 * prod(2*u+1 for u in k)
    assert bound == 53460 and max(z) <= bound <= K
    for Y, Z, C in zip(y, z, signed, strict=True):
        W = K*108 + C//(K-1)
        recovered = (-W) % (K+1)
        assert (Y, Z) == ((W+recovered)//(K+1), recovered)
    i = rows.index((4, (3, 3, 3)))
    assert (len(set(y)), y[i], z[i], signed[i]) == (165, 1280, 4420, 953573827418180)
    # Same candidate set and same axes. Compare one further height against
    # the two heights required for an area. The cost is the last multiplier.
    far = multipliers(9047773419675844608)
    assert len(far) == 3910
    for T, t in far:
        if len({level(*row, t) for row in rows}) == len(rows):
            break
    else:
        raise AssertionError("no separating height")
    assert (T, t) == (9047773419675844608, (28, 19, 1))
    return K, K*K, T


def mixed_triangles():
    """Exhaust all ordered increasing pairs of 2,3,29-smooth multipliers up to 58."""
    rows = [v for v in profiles(108, 3) if v[0] % 2 == 0]
    assert len(rows) == 80
    ps = (2, 3, 29)
    visits = sorted((turns(ps, k), k) for k in product(range(6), repeat=3)
                    if 1 < turns(ps, k) <= 58)
    assert 2**6 > 58
    tested = 0
    found = []
    for j, (L, l) in enumerate(visits):
        z = [level(*row, l) for row in rows]
        for K, k in visits[:j]:
            tested += 1
            y = [level(*row, k) for row in rows]
            code = [(L-1)*(Y-108)-(K-1)*(Z-108) for Y, Z in zip(y, z, strict=True)]
            if len(set(code)) == 80:
                found.append((K, L))
                if K == 24:
                    assert (len(set(y)), len(set(z))) == (22, 15)
                    assert rows[code.index(8328)] == (4, (3, 3, 3))
    assert found == [(24, 58), (48, 58)]
    for n in (393588, 1786284):
        assert [counts(j*n) for j in (1, 24, 58)] == [(36, 36), (96, 96), (64, 64)]
        assert 57*(channels(counts(24*n))[0]-108)-23*(channels(counts(58*n))[0]-108) == 8328
    # Compare equal steps and a single further height on precisely the even rows.
    for K, k in multipliers(75168):
        y = [level(*row, k) for row in rows]
        z = [level(*row, tuple(2*i for i in k)) for row in rows]
        if len({(K-1)*(K*(Y-108)-(Z-Y)) for Y, Z in zip(y, z, strict=True)}) == 80:
            break
    else:
        raise AssertionError("no equal-step triangle on even profiles")
    assert (K, k, len(set(y)), K*K) == (75168, (5, 4, 1), 67, 5650228224)
    assert 108*prod(2*i+1 for i in k) <= K
    for T, t in multipliers(14028152832):
        if len({level(*row, t) for row in rows}) == 80:
            break
    else:
        raise AssertionError("no single separating height on even profiles")
    assert (T, t) == (14028152832, (13, 10, 1))
    # After the first answer there is a separate choice of second visit
    # for each fiber. Test whether every fiber admits such a choice.
    def adaptive(limit):
        options = [k for L, k in [(1, (0, 0, 0)), *visits] if L <= limit]
        successes = []
        for k in options:
            groups = {}
            for row in rows:
                groups.setdefault(level(*row, k), []).append(row)
            if all(any(len({level(*row, j) for row in group}) == len(group) for j in options)
                   for group in groups.values()):
                successes.append(turns(ps, k))
        return successes
    assert adaptive(57) == []
    assert adaptive(58) == [24, 48, 58]
    return tested, found, K*K, T


def two_visits():
    # Check the adversary underlying the two-pair lower bound on a 2-D slice.
    # Heights and signed differences use the product rule at these large levels.
    checks = 0
    for a, b in product(range(5), repeat=2):
        h = 12*(a+1)*(b+1)*(b+2)*(b+3)
        answer = pair(h, 0)
        for u, v in product(range(9), repeat=2):
            y = (2-v) % 3
            x = h//(4*(b+y+1))-a-1
            assert x >= 0
            assert pair(4*(x+a+1)*(y+b+1), 0) == answer
            assert (x+a) % 3 == (y+v) % 3 == 2
            checks += 1
    return checks


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions for the numerical checks.")
    print("Direct lattice predictions and modular area checks", direct_checks())
    print("Adaptive two-visit collisions", two_visits())
    print("Height 108 full-turn probe, height there and adjacent diagonal counts", short_steps())
    print("First separating triangle, its last multiplier and first separating height", triangle_search())
    print("Even profiles, tested pairs, winners and comparison costs", mixed_triangles())
    print("Levels counted directly", counts.cache_info().currsize)
