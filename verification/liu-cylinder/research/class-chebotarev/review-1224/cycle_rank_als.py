"""Reviewer test (24 Dec), alternating least squares version of cycle_rank_w3.py.

Adam from random starts did not recover the known 8-term decomposition of X_3
(positive control failed, residual ~7), so its negatives would mean nothing.
Each table enters a term linearly, and for a fixed letter at its site the
problem is an ordinary least-squares problem with N^3 equations and 2^(u+v)
unknowns, so ALS sweeps are exact block minimizations.

Prediction under test: r(X_w) >= 2^w (exact and border, over R).
Falsifier: residual -> 0 with r = 7 at w = 3.  Computation, not proof.
usage: python cycle_rank_als.py control | python cycle_rank_als.py w2 | python cycle_rank_als.py r7 lo hi
"""
import json, sys, time
import torch

torch.set_default_dtype(torch.float64)
dev = 'cuda' if torch.cuda.is_available() else 'cpu'


def target(N):
    e = torch.eye(N, device=dev)
    return torch.einsum('ac,bd->abcd', e, e)


def term(M):
    M1, M2, M3, M4 = M
    return torch.einsum('rwib,rxia,ryja,rzjb->rwxyz', M1, M2, M3, M4)


def solve(G, B, lam):
    # G: (R, K, m) design, B: (R, N, K) right-hand sides per letter; return (R, N, m)
    GtG = G.transpose(1, 2) @ G
    m = GtG.shape[-1]
    GtG = GtG + lam * torch.eye(m, device=dev)
    rhs = G.transpose(1, 2) @ B.transpose(1, 2)          # (R, m, N)
    return torch.linalg.solve(GtG, rhs).transpose(1, 2)  # (R, N, m)


def als(N, types, restarts=64, sweeps=400, seed=0, lam0=1e-3):
    g = torch.Generator(device=dev).manual_seed(seed)
    R = restarts
    P = []
    for (u, v) in types:
        p, q = 2 ** u, 2 ** v
        P.append([torch.randn(R, N, p, q, device=dev, generator=g) for _ in range(4)])
    Y = target(N).expand(R, N, N, N, N)
    Ts = [term(M) for M in P]
    for s in range(sweeps):
        lam = lam0 * (0.98 ** s) + 1e-10
        for k, (M1, M2, M3, M4) in enumerate(P):
            p, q = M1.shape[2], M1.shape[3]
            other = sum(Ts[j] for j in range(len(P)) if j != k) if len(P) > 1 else 0
            Rk = Y - other                                         # (R,x1,x2,x3,x4)
            # site 1: T = sum M1[x1,i,b] G1[x2,x3,x4,i,b]
            G1 = torch.einsum('rxia,ryja,rzjb->rxyzib', M2, M3, M4).reshape(R, N ** 3, p * q)
            M1 = solve(G1, Rk.reshape(R, N, N ** 3), lam).reshape(R, N, p, q)
            # site 2: T = sum M2[x2,i,a] G2[x1,x3,x4,i,a]
            G2 = torch.einsum('rwib,ryja,rzjb->rwyzia', M1, M3, M4).reshape(R, N ** 3, p * q)
            M2 = solve(G2, Rk.permute(0, 2, 1, 3, 4).reshape(R, N, N ** 3), lam).reshape(R, N, p, q)
            # site 3: T = sum M3[x3,j,a] G3[x1,x2,x4,j,a]
            G3 = torch.einsum('rwib,rxia,rzjb->rwxzja', M1, M2, M4).reshape(R, N ** 3, p * q)
            M3 = solve(G3, Rk.permute(0, 3, 1, 2, 4).reshape(R, N, N ** 3), lam).reshape(R, N, p, q)
            # site 4: T = sum M4[x4,j,b] G4[x1,x2,x3,j,b]
            G4 = torch.einsum('rwib,rxia,ryja->rwxyjb', M1, M2, M3).reshape(R, N ** 3, p * q)
            M4 = solve(G4, Rk.permute(0, 4, 1, 2, 3).reshape(R, N, N ** 3), lam).reshape(R, N, p, q)
            P[k] = [M1, M2, M3, M4]
            Ts[k] = term(P[k])
    T = sum(Ts)
    res = ((T - Y) ** 2).sum(dim=(1, 2, 3, 4))
    return res.min().item(), res.median().item()


def enumerate_7():
    out = set()
    for a in range(8):
        for b in range(8 - a):
            for c in range(8 - a - b):
                d = 7 - a - b - c
                if a + 4 * b + 16 * c + 64 * d >= 64 and 64 * a + 16 * b + 4 * c + d >= 64:
                    out.add(min((a, b, c, d), (d, c, b, a)))
    return sorted(out)


T3 = [(3, 0), (2, 1), (1, 2), (0, 3)]


def types_of(counts):
    return [t for t, k in zip(T3, counts) for _ in range(k)]


if __name__ == '__main__':
    mode = sys.argv[1]
    res = {}
    if mode == 'w2':
        # w = 2 control and the three feasible 3-term mixes (up to the u<->v symmetry)
        for name, types in [('r4 control (2,0)(1,1)(1,1)(0,2)', [(2, 0), (1, 1), (1, 1), (0, 2)]),
                            ('r3 (2,0)(1,1)(0,2)', [(2, 0), (1, 1), (0, 2)]),
                            ('r3 (2,0)(2,0)(0,2)', [(2, 0), (2, 0), (0, 2)]),
                            ('r3 (1,1)(1,1)(1,1) [fails cut test]', [(1, 1)] * 3)]:
            t0 = time.time(); m, med = als(4, types)
            res[name] = [m, med]
            print(f'w=2 {name}: min {m:.3e} median {med:.3e} ({time.time()-t0:.0f}s)', flush=True)
        json.dump(res, open('als_w2.json', 'w'), indent=1)
    elif mode == 'control':
        for seed in range(2):
            t0 = time.time(); m, med = als(8, types_of((1, 3, 3, 1)), seed=seed)
            res[f'w=3 r=8 control seed {seed}'] = [m, med]
            print(f'w=3 r=8 control seed {seed}: min {m:.3e} median {med:.3e} ({time.time()-t0:.0f}s)', flush=True)
        json.dump(res, open('als_w3_control.json', 'w'), indent=1)
    else:
        combos = enumerate_7()
        lo, hi = int(sys.argv[2]), int(sys.argv[3])
        for cnt in combos[lo:hi]:
            t0 = time.time(); m, med = als(8, types_of(cnt))
            res[str(cnt)] = [m, med]
            print(f'w=3 r=7 counts{cnt}: min {m:.4f} median {med:.4f} ({time.time()-t0:.0f}s)', flush=True)
            json.dump(res, open(f'als_w3_r7_{lo}_{hi}.json', 'w'), indent=1)
