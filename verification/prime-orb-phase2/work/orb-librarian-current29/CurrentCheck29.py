"""Exact, independent finite checks of current grouping. Run with python -I -B."""
from time import perf_counter


def costs(u, v):
    return (u - 3*v, (-1)**u * (1 << v), -1, 0, 1, (1 << u) + (1 << v),
            1 + u*u + 7*v, int(u == v == 1))


def signs(n):
    return (-n, n) if n else (0,)


def check(w):
    keys, counts = {}, {}
    direct = [[0]*8 for _ in range(2)]
    for a in range(w+1):
        for b in range(w+1):
            L, K = 2*a-w, 2*b-w
            A, B = a-b, a+b-w
            assert (L-K, L+K) == (2*A, 2*B)
            edges = A, B, -A, -B
            assert tuple(f-edges[i-1] for i, f in enumerate(edges)) == (L, K, -L, -K)
            # A zero current has one canonical orientation, dimension one.
            assert all((1 if f >= 0 else -1)*abs(f) == f for f in edges)
            u, v = abs(A), abs(B)
            assert u+v == max(abs(L), abs(K)) <= w
            t, rem = divmod(w-u-v, 2)
            assert rem == 0 and t == min(a,b,w-a,w-b)
            U, V = u+t, v+t
            assert U+V == w and 0 <= t <= min(U, V)
            key = U, t, A >= 0, B >= 0
            assert key not in keys
            keys[key] = a, b
            counts[U,t] = counts.get((U,t), 0)+1
            for i, value in enumerate(costs(u,v)):
                direct[int(t>0)][i] += value

    exact = [[0]*8 for _ in range(2)]
    plain = [[0]*8 for _ in range(2)]
    bins = [0, 0]
    hist = {1:0, 2:0, 4:0}
    for U in range(w+1):
        V = w-U
        m = min(U,V)
        left = right = 0
        for t in range(m+1):
            u, v = U-t, V-t
            c = (1 if u == 0 else 2)*(1 if v == 0 else 2)
            assert counts.pop((U,t)) == c
            hist[c] += 1
            for A in signs(u):
                for B in signs(v):
                    a, ra = divmod(w+A+B, 2)
                    b, rb = divmod(w-A+B, 2)
                    assert ra == rb == 0 and 0 <= a <= w and 0 <= b <= w
                    assert keys.pop((U,t,A >= 0,B >= 0)) == (a,b)
            j = int(t>0)
            bins[j] += 1
            for i, value in enumerate(costs(u,v)):
                exact[j][i] += c*value
                plain[j][i] += value
            if t:
                left += 1 << u
                right += 1 << v
            else:
                assert (1 << u, 1 << v) == (1 << U, 1 << V)
        assert left + (1 << (U-m)) == 1 << U
        assert right + (1 << (V-m)) == 1 << V
        assert left + right < (1 << U) + (1 << V)
    assert not keys and not counts and exact == direct
    assert direct[0][4] == (4*w if w else 1)
    assert direct[1][4] == max(w-1,0)**2
    for j in (0,1):
        for i in range(3,8):
            assert plain[j][i] <= direct[j][i] <= 4*plain[j][i]
        for i in (4,5,6):
            assert 4*plain[j][i] - direct[j][i] >= 4*bins[j] - direct[j][4]
    assert direct[0][2] > 4*plain[0][2]  # negative constant reverses upper bound
    if w in (2,4):
        j = int(w == 4)
        assert direct[j][7] == 4 and plain[j][7] == 1
    return [(w+1)**2, *bins, *hist.values()]


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Assertions required. Remove -O.")
    start = perf_counter()
    results = [check(w) for w in range(129)]
    print("pairs boundary_bins interior_bins multiplicities_1_2_4")
    print(*map(sum,zip(*results)))
    print(f"PASS w=0..128 in {perf_counter()-start:.3f}s")
