"""Dec 14 case 5 (w = 8, N = 256, 8 hash counters + 14 dense terms): `project` with unit F.

For F in {E00-E01, E00-E10, E00-E02} (|F| <= 1, tr F = 1, sum F = 0):
  * exact rational rank of joint(t,F) (256 x 5632) with FLINT;
  * if 2*rank <= N: an LLL-reduced integer left-kernel vector f, q with f_q != 0, and the
    lifted witness f~(a,b,c,d) = [d=q] f_b F(a,c) (Lean liftTest);
  * independent verification: <f~,T_j> summed word by word over supp f~, with hash counters
    evaluated by the original check_local and dense terms by their four faces;
    <f~,Y> summed directly.
Also the two-sided test with larger random supports (LLL dimension ~ 200).
Computation, not proof.  Writes results_dec14_case5_project.json.
"""
import json, time
from pathlib import Path
import numpy as np
import flint
import dp_core as C
import dp_lists as L
import dp_twosided as T2
from dec14_fullsize import regen_hashes, block_float

HERE = Path(__file__).parent


def main():
    t0 = time.time()
    rng = np.random.default_rng(5)
    case = json.loads(L.REPLAY.with_name('adversarial_certificates.json').read_text())[4]
    w = case['w']; N = 1 << w
    hashes = regen_hashes(case)
    terms = [L.hash_term(w, h) for h in hashes]
    for k, faces in enumerate(L.dense_terms(w, case['dense_count'], np.random.default_rng(case['seed'] + 100000))):
        terms.append(L.faces_to_term(w, faces, 'digitcut' if k <= w else ('transpose' if k < w + 3 else 'random')))

    def T_at(j, a, b, c, d):
        return L.check_local(hashes[j], w, (a, b, c, d)) if j < len(hashes) else C.read(terms[j], ((a, b), (c, d)))

    out = dict(case=5, w=w, N=N, r=len(terms), terms=[dict(kind=t['kind'], u=t['u'], v=t['v']) for t in terms], F={})
    E = np.eye(N, dtype=np.int64)
    for name, (i, j) in {'E00-E01': (0, 1), 'E00-E10': (1, 0), 'E00-E02': (0, 2)}.items():
        F = np.outer(E[0], E[0]).copy(); F[i, j] -= 1
        J = np.concatenate([block_float(t, F) for t in terms], axis=1)
        t1 = time.time()
        rk = flint.fmpz_mat(J.shape[0], J.shape[1], [int(x) for x in J.ravel()]).rank()
        rec = dict(max_F=1, tr_F=int(np.trace(F)), sum_F=int(F.sum()), joint_rank_exact=int(rk),
                   threshold=N // 2, separating=bool(2 * rk <= N), rank_seconds=round(time.time() - t1, 1))
        if rec['separating'] and name == 'E00-E01':
            t1 = time.time()
            basis, sat = C.kernel_lattice(J.T, N)          # saturated left kernel, LLL-reduced
            nul = len(basis)
            f = min(basis, key=lambda v: (max(abs(x) for x in v), sum(1 for x in v if x)))
            q = int(np.argmax(np.abs(f)))
            # independent verification over the support of f~ (d = q, (a,c) in supp F, b in supp f)
            suppF = [(int(a), int(c)) for a, c in zip(*np.nonzero(F))]
            suppf = [b for b in range(N) if f[b]]
            pair = []
            for jj in range(len(terms)):
                pair.append(sum(f[b] * int(F[a, c]) * T_at(jj, a, b, c, q) for b in suppf for (a, c) in suppF))
            ytot = sum(f[b] * int(F[a, c]) for b in suppf for (a, c) in suppF if a == c and b == q)
            rec['lifted_witness'] = dict(kernel_dim=int(nul), kernel_saturated=bool(sat), q=q, f_q=int(f[q]), max_f=max(abs(x) for x in f),
                                         support_f=len(suppf), max_entry=max(abs(x) for x in f) * 1,
                                         support=len(suppf) * len(suppF),
                                         pairings=pair, all_zero=all(p == 0 for p in pair), target_pairing=int(ytot),
                                         ok=bool(all(p == 0 for p in pair) and ytot != 0),
                                         lean_project_bound_log2=(7 * 0 + 24) * w,
                                         seconds=round(time.time() - t1, 1))
        if name == 'E00-E01':
            rec['two_sided_large_support'] = two_sided_large(terms, F, J, N, rng, T_at)
        out['F'][name] = rec
        print(name, {k: v for k, v in rec.items() if k not in ('lifted_witness', 'two_sided_large_support')},
              rec.get('lifted_witness', {}).get('ok'), rec.get('lifted_witness', {}).get('max_f'),
              rec.get('two_sided_large_support', {}).get('max_H'), flush=True)
    out['seconds'] = round(time.time() - t0, 1)
    (HERE / 'results_dec14_case5_project.json').write_text(json.dumps(out, indent=1, default=int))
    print('done', out['seconds'])


def two_sided_large(terms, F, J, N, rng, T_at, trials=3, n_off=200, n_diag=24):
    r = len(terms)
    Mmat = np.stack([J[:, j * N:(j + 1) * N].ravel() for j in range(r)])
    diag = np.array([a * N + a for a in range(N)])
    off = np.setdiff1d(np.arange(N * N), diag)
    best = None
    for _ in range(trials):
        S = np.sort(np.concatenate([rng.choice(diag, n_diag, replace=False), rng.choice(off, n_off, replace=False)]))
        ker = T2.lll_kernel(Mmat[:, S], len(S), max_dim_for_lll=400)
        for v in ker:
            trH = sum(int(v[i]) for i, s in enumerate(S) if s // N == s % N)
            if trH and (best is None or T2._hmax(v) < best[0]):
                best = (T2._hmax(v), S, v)
    if best is None:
        return dict(found=False)
    h, S, v = best
    H = {(int(s) // N, int(s) % N): int(c) for s, c in zip(S, v) if int(c)}
    suppF = [(int(a), int(c)) for a, c in zip(*np.nonzero(F))]
    pair = [sum(int(F[a, c]) * hv * T_at(j, a, b, c, d) for (a, c) in suppF for (b, d), hv in H.items())
            for j in range(r)]
    ytot = sum(int(F[a, c]) * hv for (a, c) in suppF for (b, d), hv in H.items() if a == c and b == d)
    return dict(found=True, support_size=len(S), max_H=int(h), max_f=int(h), support_H=len(H),
                verify=dict(pairings=pair, all_zero=all(p == 0 for p in pair), target_pairing=int(ytot),
                            ok=bool(all(p == 0 for p in pair) and ytot != 0)))


if __name__ == '__main__':
    main()
