"""The five Dec 14 adversarial lists at their original widths (8, 9, 12, 15, 8).

Regenerates the hash counters exactly as replay(case) does (same seeds, same calls,
digest checked against adversarial_certificates.json) and the dense terms of case 5.

* Cases 1-4 (hash counters only): check_local returns 0 whenever a label is odd, so
  joint(t,F) has zero rows at every odd b and 2*rank <= N for every F.  The single
  crossing word x = (0,1,0,1) has Y(x) = 1 and T_j(x) = 0 for all j, a height-1 witness.
  Verified by calling check_local on x for every regenerated hash.
* Case 5 (8 hash counters + 14 dense terms, N = 256): spot joint ranks for a few F
  (unit and height <= N), and the two-sided test f = F(a,c) H(b,d) on random supports,
  verified by direct evaluation of every term on every word in supp F x supp H
  (check_local for hash counters, the four faces for dense terms).
Computation, not proof.  Writes results_dec14_fullsize.json.
"""
import json, time, hashlib
from pathlib import Path
import numpy as np
import flint
import dp_core as C
import dp_lists as L
import dp_twosided as T2

HERE = Path(__file__).parent
CERT = L.REPLAY.with_name('adversarial_certificates.json')


def regen_hashes(case):
    w = case['w']; m = 1 << (w - 1)
    rng = np.random.default_rng(case['seed'])
    old = L.sample_blocks(2 * m, 128, rng)
    hashes = [L.color_sample(m, old, rng, 1 << (w // 3)) for _ in range(case['hash_count'])]
    assert hashlib.sha256(json.dumps(hashes, separators=(',', ':')).encode()).hexdigest() == case['digest']
    return hashes


def block_float(t, F):
    """Exact block via float64 BLAS (all partial sums < 2^53 for |F| <= N at w = 8)."""
    N = t['A'].shape[0]; U, V = 1 << t['u'], 1 << t['v']
    Af = t['A'].reshape(N, U * V).astype(float); Cf = t['C'].reshape(N, U * V).astype(float)
    Phi = (Af.T @ F.astype(float) @ Cf).reshape(U, V, U, V).transpose(0, 3, 2, 1).reshape(U * V, U * V)
    Bl = t['B'].reshape(N, U * V).astype(float) @ Phi @ t['D'].reshape(N, U * V).astype(float).T
    assert np.max(np.abs(Bl)) < 2 ** 52
    return np.rint(Bl).astype(np.int64)


def rank_lower(J, rng, p=C.P1, cols=None):
    """rank_p(J R) <= rank_Q(J) for a random R (lower bound, equality w.h.p.)."""
    n, m = J.shape
    k = cols or min(m, n + 16)
    R = rng.integers(0, 1 << 20, size=(m, k)).astype(float)
    JR = J.astype(float) @ R
    if np.max(np.abs(JR)) < 2 ** 52:
        X = np.rint(JR).astype(np.int64) % p
    else:
        X = (J.astype(object) @ R.astype(np.int64).astype(object)) % p
    return flint.nmod_mat(n, k, [int(x) for x in np.asarray(X).ravel()], p).rank()


def main():
    t0 = time.time()
    rng = np.random.default_rng(1214)
    cases = json.loads(CERT.read_text())
    out = dict(numpy=np.__version__, replay_sha256=L.replay_sha256(), cases=[])
    for ci, case in enumerate(cases):
        w = case['w']; N = 1 << w
        hashes = regen_hashes(case)
        rec = dict(case=ci + 1, w=w, N=N, hash_count=case['hash_count'], dense_count=case['dense_count'],
                   digest_ok=True)
        x = (0, 1, 0, 1)
        rec['odd_word'] = dict(word=list(x), Y=1, hash_readings=[L.check_local(h, w, x) for h in hashes])
        if case['dense_count'] == 0:
            rec['odd_word']['separates'] = all(v == 0 for v in rec['odd_word']['hash_readings'])
            rec['note'] = ('hash counters vanish on odd labels: joint has zero odd rows, so 2*rank <= N for '
                           'every F (Dense.columns fails at F = I; project applies with B = 0)')
            out['cases'].append(rec); print(rec, flush=True); continue
        # case 5: hash counters as faces + dense terms
        terms = [L.hash_term(w, h) for h in hashes]
        for k, faces in enumerate(L.dense_terms(w, case['dense_count'], np.random.default_rng(case['seed'] + 100000))):
            kind = 'digitcut' if k <= w else ('transpose' if k < w + 3 else 'random')
            terms.append(L.faces_to_term(w, faces, kind))
        dense_readings = [C.read(t, ((0, 1), (0, 1))) for t in terms[len(hashes):]]
        rec['odd_word']['dense_readings'] = dense_readings
        rec['odd_word']['separates'] = all(v == 0 for v in rec['odd_word']['hash_readings'] + dense_readings)
        rec['terms'] = [dict(kind=t['kind'], u=t['u'], v=t['v']) for t in terms]
        E = np.eye(N, dtype=np.int64)
        Fs = {'E00': np.outer(E[0], E[0]), 'I': np.eye(N, dtype=np.int64)}
        F = np.outer(E[0], E[0]).copy(); F[0, 1] = -1; Fs['E00-E01'] = F
        F = np.outer(E[0], E[0]).copy(); F[1, 0] = -1; Fs['E00-E10'] = F
        F = np.outer(E[0], E[0]).copy(); F[0, 2] = -1; Fs['E00-E02'] = F
        Fs['N*I-J'] = N * np.eye(N, dtype=np.int64) - np.ones((N, N), np.int64)
        spot = {}
        for name, F in Fs.items():
            blocks = [block_float(t, F) for t in terms]
            J = np.concatenate(blocks, axis=1)
            spot[name] = dict(max_F=int(np.max(np.abs(F))), tr=int(np.trace(F)), sum=int(F.sum()),
                              joint_rank_lower=rank_lower(J, rng), threshold=N // 2)
            if name in ('E00-E01', 'E00-E10', 'E00-E02', 'N*I-J'):
                spot[name]['two_sided'] = two_sided_big(terms, hashes, w, F, blocks, rng)
            print(name, {k: v for k, v in spot[name].items() if k != 'two_sided'},
                  spot[name].get('two_sided', {}).get('max_H'), flush=True)
        rec['spot'] = spot
        out['cases'].append(rec)
    out['seconds'] = round(time.time() - t0, 1)
    (HERE / 'results_dec14_fullsize.json').write_text(json.dumps(out, indent=1, default=int))
    print('done', out['seconds'])


def two_sided_big(terms, hashes, w, F, blocks, rng, trials=8):
    N = 1 << w
    Mmat = np.stack([b.ravel() for b in blocks])                 # r x N^2
    diag = np.array([a * N + a for a in range(N)])
    off = np.setdiff1d(np.arange(N * N), diag)
    best = None
    for _ in range(trials):
        S = np.sort(np.concatenate([rng.choice(diag, 16, replace=False),
                                    rng.choice(off, 3 * len(terms), replace=False)]))
        ker = T2.lll_kernel(Mmat[:, S], len(S))
        short = sorted(ker, key=T2._hmax)[:12]
        pool = list(ker) + [a + b for i, a in enumerate(short) for b in short[i + 1:]] + \
               [a - b for i, a in enumerate(short) for b in short[i + 1:]]
        for v in pool:
            trH = sum(int(v[i]) for i, s in enumerate(S) if s // N == s % N)
            if trH == 0:
                continue
            h = T2._hmax(v)
            if best is None or h < best[0]:
                best = (h, S, v)
    if best is None:
        return dict(found=False)
    h, S, v = best
    H = {(int(s) // N, int(s) % N): int(c) for s, c in zip(S, v) if int(c) != 0}
    # independent verification: evaluate every term on every word in supp F x supp H
    suppF = [(int(a), int(c)) for a, c in zip(*np.nonzero(F))]
    if len(suppF) * len(H) > 400000:
        return dict(found=True, max_H=h, max_f=int(np.max(np.abs(F))) * h, verified=None)
    pair = []
    for j, t in enumerate(terms):
        tot = 0
        for (a, c) in suppF:
            for (b, d), hv in H.items():
                x = (a, b, c, d)
                val = L.check_local(hashes[j], w, x) if j < len(hashes) else C.read(t, ((a, b), (c, d)))
                tot += int(F[a, c]) * hv * val
        pair.append(tot)
    ytot = sum(int(F[a, c]) * hv for (a, c) in suppF for (b, d), hv in H.items() if a == c and b == d)
    return dict(found=True, max_H=h, max_f=int(np.max(np.abs(F))) * h, support_H=len(H),
                tr_H=sum(hv for (b, d), hv in H.items() if b == d),
                verify=dict(pairings=pair, all_zero=all(p == 0 for p in pair), target_pairing=ytot,
                            ok=bool(all(p == 0 for p in pair) and ytot != 0)))


if __name__ == '__main__':
    main()
