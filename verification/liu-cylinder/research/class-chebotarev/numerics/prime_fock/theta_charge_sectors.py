"""Ray-class theta for K = Q vs the Neveu-Schwarz Fock character restricted to a charge class.

Doubled-energy variable x (x^2 = q). NS states: particles S+ and holes S- (finite sets of modes n >= 0,
each of doubled energy 2n+1); charge = |S+| - |S-|. Boson-fermion correspondence predicts
  sum_{states, charge = c mod k} x^{energy}  =  (sum_{m = c mod k} x^{m^2}) / prod_{n>=1} (1 - x^{2n}).
The numerator is the residue-class theta (Hecke's ray theta for Q, modulus k, coset c, trivial parity)."""
D = 240
def fock_by_charge(D):
    # generating polynomial in x, graded by charge: dict charge -> coeff list
    from collections import defaultdict
    poly = {0: [1] + [0] * D}
    for n in range(0, D):
        e = 2 * n + 1
        if e > D: break
        new = defaultdict(lambda: [0] * (D + 1))
        for c, co in poly.items():
            for dc in (0, 1, -1):          # mode empty, particle, hole
                tgt = new[c + dc]
                sh = 0 if dc == 0 else e
                for i in range(D + 1 - sh):
                    if co[i]: tgt[i + sh] += co[i]
        # (particle and hole in the same mode: charge 0, energy 2e)
        for c, co in poly.items():
            tgt = new[c]
            for i in range(D + 1 - 2 * e):
                if co[i]: tgt[i + 2 * e] += co[i]
        poly = dict(new)
    return poly
def inv_eta_like(D):
    # 1 / prod_{n>=1} (1 - x^{2n}) up to x^D
    p = [1] + [0] * D
    for n in range(1, D // 2 + 1):
        s = 2 * n
        for i in range(s, D + 1):
            p[i] += p[i - s]
    return p
F = fock_by_charge(D)
P = inv_eta_like(D)
ok = True
for k in (2, 3, 4, 5):
    for c in range(k):
        lhs = [0] * (D + 1)
        for ch, co in F.items():
            if ch % k == c:
                lhs = [a + b for a, b in zip(lhs, co)]
        th = [0] * (D + 1)
        m = -int(D ** 0.5) - 1
        while m * m <= D or m < 0:
            if m * m <= D and m % k == c: th[m * m] += 1
            m += 1
            if m > int(D ** 0.5) + 1: break
        rhs = [sum(th[j] * P[i - j] for j in range(i + 1)) for i in range(D + 1)]
        same = lhs == rhs
        ok &= same
        print(f"k={k} c={c}: Fock(charge = c mod k) == theta_(c mod k) / prod(1-q^n)  up to x^{D}: {same}")
print("ALL MATCH" if ok else "MISMATCH")
