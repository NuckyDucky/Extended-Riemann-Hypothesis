"""Reviewer test (24 Dec): is the exact/border four-cycle rank of the crossing X_3 below 2^3 = 8 over R?

X_w(x1,x2,x3,x4) = [x1=x3][x2=x4], N = 2^w.  A term of type (u,v) (u+v <= w) is
  sum_{i,j<2^u; a,b<2^v} t1(x1,i,b) t2(x2,i,a) t3(x3,j,a) t4(x4,j,b)
(Term.contract in OpenAI PatchCrossing: bonds 2^u on edges 12,34 and 2^v on edges 23,41).
Smaller types embed in larger ones, so only u+v = w is searched.

Prediction under test ("averaged-cut diversity is spectral", normalized gap g = 1):
  r(X_w) >= 2^w for exact AND border decompositions over every field.
Falsifier: a 7-term real decomposition at w = 3 with residual -> 0 (a border
decomposition also counts, since spectral points are degeneration-monotone).
Positive control: the 8-term tensor-power decomposition (types 1x(3,0),3x(2,1),3x(1,2),1x(0,3)).
Least squares, random restarts.  Computation, not proof: a positive residual floor is only evidence.
"""
import itertools, json, sys, time
import torch

torch.set_default_dtype(torch.float64)
dev = 'cuda' if torch.cuda.is_available() else 'cpu'
W = 3
N = 2 ** W
TYPES = [(3, 0), (2, 1), (1, 2), (0, 3)]


def target():
    e = torch.eye(N, device=dev)
    return torch.einsum('ac,bd->abcd', e, e)


def fit(counts, restarts=64, steps=8000, seed=0, lr=0.03):
    torch.manual_seed(seed)
    types = [t for t, k in zip(TYPES, counts) for _ in range(k)]
    params = []
    for (u, v) in types:
        p, q = 2 ** u, 2 ** v
        params.append([(0.5 * torch.randn(restarts, N, p, q, device=dev)).requires_grad_() for _ in range(4)])
    opt = torch.optim.Adam([t for P in params for t in P], lr=lr)
    sched = torch.optim.lr_scheduler.CosineAnnealingLR(opt, T_max=steps, eta_min=lr * 0.01)
    Y = target()
    for s in range(steps):
        opt.zero_grad()
        T = 0
        for (M1, M2, M3, M4) in params:
            T = T + torch.einsum('rwib,rxia,ryja,rzjb->rwxyz', M1, M2, M3, M4)
        loss = ((T - Y) ** 2).sum(dim=(1, 2, 3, 4))
        loss.sum().backward()
        opt.step()
        sched.step()
    return loss.min().item()


def enumerate_7():
    out = set()
    for a in range(8):
        for b in range(8 - a):
            for c in range(8 - a - b):
                d = 7 - a - b - c
                # flattening-rank necessary conditions on the two edge cuts (N^2 = 64)
                if a + 4 * b + 16 * c + 64 * d >= 64 and 64 * a + 16 * b + 4 * c + d >= 64:
                    out.add(min((a, b, c, d), (d, c, b, a)))
    return sorted(out)


if __name__ == '__main__':
    mode = sys.argv[1] if len(sys.argv) > 1 else 'control'
    res = {}
    if mode == 'control':
        for seed in range(2):
            t0 = time.time()
            m = fit((1, 3, 3, 1), seed=seed)
            res[f'control r=8 (1,3,3,1) seed {seed}'] = m
            print(f'control seed {seed}: min residual {m:.3e}  ({time.time()-t0:.0f}s)', flush=True)
        json.dump(res, open('cycle_rank_w3_control.json', 'w'), indent=1)
    else:
        combos = enumerate_7()
        lo, hi = int(sys.argv[2]), int(sys.argv[3])
        for cnt in combos[lo:hi]:
            t0 = time.time()
            m = fit(cnt)
            res[str(cnt)] = m
            print(f'r=7 counts{cnt}: min residual {m:.4f}  ({time.time()-t0:.0f}s)', flush=True)
            json.dump(res, open(f'cycle_rank_w3_r7_{lo}_{hi}.json', 'w'), indent=1)
