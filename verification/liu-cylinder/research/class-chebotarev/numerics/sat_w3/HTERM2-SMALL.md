# Two-H-term kernel bound: small-n evidence and what each open class actually needs (24 December)

**Question.** Let K(M1,N1,M2,N2) = {V : V^T = M1 V N1 + M2 V N2}, over F2, with n x n matrices.
Is dim K <= n(n+1)/2? At n = 8 that is dim K <= 36, the two-term analogue of lemma (ii).

## Exhaustive and random checks (`hterm2_small.py`)

Reductions used:
- **Gauge.** V = A W B maps M to B^{-T} M A and N to B N A^{-T}.
- **Term swap.**
- **Symmetry.** (M,N) -> (N^T, M^T), since U = V^T satisfies an equation of the same form.

So WLOG M1 = I_r (+) 0, and r is the maximal rank among the four matrices. At r = n the stabiliser acts on N1 by
similarity.

| n | coverage | max dim K | n(n+1)/2 |
|---|---|---|---|
| 2 | all 65,536 tuples | 3 | 3 |
| 3 | r = 3: N1 over all 14 similarity classes, M2 and N2 free (3.7M) | 6 | 6 |
| 3 | r = 2: all others of rank <= 2 (40.7M) | 4 | 6 |
| 3 | r = 1 (125K) | 2 | 6 |
| 4 | 40K random, uniform and low-rank-biased | 10 | 10 |

**Result.** The conjecture holds for all n <= 3 over F2 (complete case split) and is attained at n = 4. It stays
**unproved at n = 8**.

## Sharpening: the open classes need much less than 36

A class with exactly two H terms is excluded once rank_{14|23}(X - H1 - H2) > R. Here R is the {14}|{23} rank
budget of the other terms: 16 per (2,1), 4 per (1,2) and 1 per V. Equivalently, it is excluded once
dim K < 64 - R. A class with two V terms is handled through its mirror.

| class | via | R | dim K bound that closes it |
|---|---|---|---|
| (2,0,2,3) | as is | 11 | <= 52 |
| (2,0,3,2) | as is | 14 | <= 49 |
| (1,4,0,2) | mirror (2,0,4,1) | 17 | <= 46 |
| (2,1,0,4) | as is | 20 | <= 43 |
| (0,5,0,2) | mirror (2,0,5,0) | 20 | <= 43 |
| (2,1,1,3) | as is | 23 | <= 40 |
| (2,1,2,2) | as is | 26 | <= 37 |

So the full 36 is needed nowhere. A proof of dim K <= 52 for two H terms would already close (2,0,2,3); <= 43
would close four classes.

**Easy partial bound.** K lies inside {V : V^T - M1 V N1 in M2 F N2}, so by (ii),
dim K <= 36 + min(rk M1 * rk N1, rk M2 * rk N2). This closes nothing when all four matrices have high rank. The hard
case is all four invertible.

## Adversarial search and a failed proof route (24 December, later)

- **Adversarial local search** (`hterm2_adversary.py`). It batch-evaluates every single-bit flip of (M1, N1, M2, N2) and moves to a best neighbour, allowing sideways moves, from optimal, semi-random and random starts (12 restarts × 300 steps). The maximum dim K reached is **exactly** n(n+1)/2 at n = 4, 5, 6 (10, 15, 21). No counterexample was found.
  - **Correction (calibration, same day): this search is too weak to count as evidence.** `hterm3_adversary.py` runs the same search with k H terms. At n = 3 with k = 8 or 9 terms it still tops out at dim 6. Yet with k = 9 the choice L = S, which has Schmidt rank n² = 9, gives dim 9. So the local search cannot find bad points that are known to exist. Its "never exceeds" results at n = 4–6, and for k = 3–6, say nothing.
  - **Only the exhaustive n ≤ 3 case split stands as evidence.** A meaningful test at n ≥ 4 needs a structured search, for example over L close to S or over gauge-reduced normal forms, not single-bit hill-climbing.
- **Why the single-H proof does not extend directly.** The triangular injection of lemma (ii) generalizes to an induction on n: split off one row and column. The lower-right block of the equation decouples when M_{i,21} = 0 and N_{i,12} = 0 for both terms. In gauge-invariant form this needs nonzero x, y with M₁x, M₂x ∈ span(y) and N₁ᵀy, N₂ᵀy ∈ span(x): a pencil eigenvector of (M₁, M₂) compatible with one of (N₁ᵀ, N₂ᵀ). That is 4(n−1) conditions against 2(n−1) unknowns, so it fails for generic matrices. Upper semicontinuity of dim K does not help either, since it bounds generic points, not special ones. **A proof needs a different idea.**
- **Structured exhaustive test at n = 4** (`hterm2_n4_rank1.py`). M₁ = I, N₁ over all 34 similarity classes of 4×4 matrices over F₂ (|GL₄(F₂)| = 20,160), and M₂ = uvᵀ, N₂ = xyᵀ over all rank-one pairs: 1,721,250 cases. **Max dim K = 9 ≤ 10.** This covers every rank-one perturbation of the single-term optimum. Unlike the hill-climbing, it is exhaustive on its family. Higher-rank second terms at n = 4 (about 5·10⁸ cases with N₂ free) are not yet covered.
