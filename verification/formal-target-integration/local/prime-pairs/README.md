# Section 7 and signed prime pairs

This calculation uses the exact pole-removed target in `ExtendedRiemannHypothesis.Statement`. It works on the rational Galois overfields $L$ containing a primitive twelfth root and the discriminant −23 sextic $W$. Write $B=L^{[G,G]}$ for the maximal abelian subfield, where $G=\mathrm{Gal}(L/\mathbb Q)$.

## The arithmetic estimate

Write $d_F=[F:\mathbb Q]$ and let $1_F(p)$ indicate complete splitting in $F$. For $m/2<p\le m$ let
$$
a_p=(d_B1_B(p)-d_L1_L(p))\log p,\qquad S_m=\sum_{m/2<p\le m}a_p.
$$
The sign is base minus upper. The degree-24 application retains the primes $1\bmod12$ with weights $+8\log p$ on a three-cycle and $-16\log p$ on full splitting. All other marks vanish in cells $m\ge46$.

Take $X=e^U,\;Y=e^V,\;V=(1+\delta)U$. For $m$ from $\lfloor X\rfloor$ to $\lceil Y\rceil-1$ let $l_m=\max(U,\min(V,\log m))$ and $\mu_m=e^{-l_m}-e^{-l_{m+1}}$. Write
$$
F_H(U,V)=\sum_m\mu_m
 \sum_{\substack{m/2<p,q\le m\\|p-q|>H}} a_pa_q .
$$
Each pair is ordered. The sum keeps its signs through the final addition.

For each field in this family and each $0<\varepsilon<1/2$, it suffices to find a fixed $\delta>0$ and arbitrarily large $U$ with
$$
 F_{\lfloor X^\varepsilon\rfloor}(U,(1+\delta)U)\le X^\varepsilon.
$$
This is a sufficient arithmetic hypothesis. The Lean proof of the implication does not establish this estimate.

## What the proof removes

The exact square of a cell score is a sum over ordered pairs. Each prime has at most $2H+1$ integer neighbors within distance $H$, itself included. From $2|a_pa_q|\le a_p^2+a_q^2$ and the cardinality bound for a shell, Lean gives
$$
\left|\sum_m\mu_m S_m^2-F_H(U,V)\right|
\le (2H+1)(d_B+d_L)^2V^2(V-U).
$$
Using a smaller exponent in the hypothesis absorbs this entire contribution into the desired exponential budget. The existing relative-area argument, Dirichlet base, Galois descent, mixed-theta continuation and pole removal then lead to the supplied ERH statement. A failure would require one fixed overfield with a zero satisfying $1/2<\Re w\le7/8$ and positive excess in $F_H$ for every sufficiently late start at every fixed width, for one fixed exponent.

Liu's suffix counts and the finite differences of Tau Ceti's normalized Riesz sums read the same $S_m$. This computation masks higher powers explicitly. It makes no assertion that the full relative ideal series has only prime terms.

## Finite check on the degree-24 labels

The interval program uses the archived scan with SHA-256 `a8594c30c06beb27e29d3bf64fcb073a983572dc5801294589718e30f77c6255`. It integrates the full state between successive prime entries and exits with exact rational weights $1/x-1/y$. Logarithm bounds and all rounding use integers. The calculation relies on the scan's prime classifications.

| $t$ | Window $[t^4,t^5]$ | Distant pair sum at $H=t$, rounded outward | Upper bound on positive area, rounded up |
|---:|---:|---:|---:|
| 32 | 1,048,576 to 33,554,432 | [−355.353, −355.352] | 21.647 |
| 36 | 1,679,616 to 60,466,176 | [−388.013, −388.012] | 21.785 |
| 40 | 2,560,000 to 102,400,000 | [−419.390, −419.389] | 21.381 |
| 48 | 5,308,416 to 254,803,968 | [−427.414, −427.413] | 28.784 |

Here $\delta=\varepsilon=1/4$. For the area upper bound the computation uses $3\log t+(\sum_m\mu_m S_m^2)/6$. This follows by applying the cell inequality to $S_m/6$ and multiplying by six. The windows overlap. These finite interval checks do not provide the required arbitrarily late windows.

## Key files

- `SignedPrimePairCells.lean` gives the degree score, square identity and clipped cell inequality.
- `SignedPrimePairArea.lean` bounds the diagonal and passes to relative area.
- `SignedPrimePairDistance.lean` bounds the entire band of nearby primes.
- `SignedPrimePairReadings.lean` identifies the Liu and Tau Ceti calculations.
- `SignedPrimePairERH.lean` connects the field implication and Dottie alternative.
- `SignedPrimePairEndgame.lean` proves the distant-pair implication and its obstruction.
- `SignedPrimePairTower.lean` specializes the calculation to the 24-over-8 tower and descends to the sextic.
- `check-pair-windows.cjs` and `pair-windows.json` give the integer interval check and exact reported enclosures.

- `SignedPrimePairEnergy.lean` supplies the scaled finite-window inequality.
- `SignedPrimePairStrip.lean` proves the zero obstruction directly in the open right half of the strip.

## Reproduction and scope

The Windows arithmetic and tower jobs both replay the shared Cells, Area and Distance modules. A declaration counted in both jobs is still a single result. The Windows workflow reuses the SHA-256 checked Step 5 suppliers and mathlib pin. It compiles Cells, Area, Distance, Energy, Peaks and Count. It also checks the Liu suffix declarations, the count implication and six compositum dependencies. The hosted packet omits the TenthPass and Tau Ceti environments. The script copies the unmodified shared declarations through `field_of_pairs`, `far_to_pairs` and `tower_and_sextic_of_restricted` into `HostedSharedPairs.lean`. The generated sources are included in the evidence. The Witness and Strip modules use the corresponding checked subsets in place of the larger local imports. A separate strip proof uses the mixed-theta factorization directly. Hosted replay covers precisely the modules listed in its receipt.

For the complete pole-removed target use the full local Lean 4.35 environment. In a checkout directly under ERH-Local, run `RUN-PRIME-PAIRS.cmd`. From another directory, pass `--root` with the absolute ERH-Local path. The launcher uses four Lean threads and a 16384 MiB Lean memory threshold, with one module at a time. It checks the compiler hash, uses fresh output paths, audits all named theorems and runs `ReplayOne.lean` on each new object. It records failures and continues with independent modules. `python replay_local.py --check-plan` is a static inventory check only. The linked entry points are `FieldTarget.PrimePairs.supplied_erh_of_distant_pairs` and `FieldTarget.PrimePairs.failure_forces_distant_pairs`. The arithmetic premise is explicit in the former.

The Ubuntu job builds the repository's C++ scanner up to 254803968, checks its archived SHA-256 after line-ending normalization and compares the complete output of `node check-pair-windows.cjs scan.tsv actual.json` to the checked-in JSON. This tests the arithmetic on the scanner's labels separately from the Lean replay.

## One-sided test

For each shell let $D_m=\sum_p a_p^2$ and $A_m=(2H+1)D_m$. Let $F_{H,m}$ denote the inner ordered sum in the definition of $F_H$. In `SignedPrimePairPeaks.lean` the reduced score is
$$
  R_m=\mathbf 1_{S_m>0}\sqrt{\max(0,F_{H,m}-2A_m)}.
$$
A nonzero contribution requires both $S_m>0$ and $S_m^2>A_m$. The discarded part satisfies $0\le (S_m)_+-R_m$ and $((S_m)_+-R_m)^2\le 3A_m$. Its integrated cost is at most $(1/2+3(2H+1)(d_B+d_L)^2 V^2)(V-U)$.

The one-sided budget integrates $R_m$ against the original positive-area weight $2(e^{-l_m/2}-e^{-l_{m+1}/2})$. With $H=\lfloor e^{\kappa U}\rfloor$ the cofinal budget for the reduced score is equivalent to the original relative area condition. The forward implication uses the reduced score at half the requested exponent. This criterion keeps all high positive terms that survive the cutoff and ignores large negative excursions. The interval check also tests every constant state for a potentially positive $R_m$.

## A count that suffices

Let $N$ count the integer cutoffs in the clipped window for which $R_m>0$. The contribution per such cell is at most $(d_B+d_L)V e^{-U/2}$. Accordingly, for each $0<\kappa<1/2$ it suffices to find a fixed $\delta>0$ and arbitrarily large $U$ such that
$$
   N\left(H=\lfloor X^\kappa\rfloor,\ U,\ (1+\delta)U\right)
   \le X^{1/2+\kappa/2}.
$$
The implication is in `SignedPrimePairCount.lean` and `SignedPrimePairWitness.lean`. The latter also proves the reverse obstruction for an individual Galois field failing its strip statement. A counted cell must have $S_m>0$ and $S_m^2>3D_m$ for every choice of $H$, including zero. Each has a Liu suffix discrepancy above every $E$ satisfying $(E\log m)^2\le A_m$. The linked local module adds the Tau Ceti readout and the exact supplied ERH statement.

The four overlapping windows together cover 253,755,392 integer shell indices. Directed bounds on the archived labels give $(S_m)_+^2 \le 2D_m$ everywhere in this union. This excludes a counted cell at every separation within the tested range. No cofinal extension is inferred.

### Independent finite classification

`check_binary_forms.cpp` builds a separate sieve on numbers congruent to one modulo 12. It enumerates the values of $x^2+xy+6y^2$ and $2x^2+xy+3y^2$ using $4An=(2Ax+y)^2+23y^2$ for $A=1,2$. For each prime in the progression from $2^{18}$ to 254803968 it compares the predicted weights −16, 8 and 0 (first form, second form, neither) with the scanner. This tests both present and omitted labels. The program checks a finite equality, with no claim of an all-prime classification theorem.

The small-shell check in `SignedPrimePairSmallShell.lean` uses a direct trial divisor and cubic root enumeration at $m=673$. The seven contributing primes are 349, 397, 409, 541, 577, 601 and 673, with coefficient 8. Their squared sum exceeds six times the diagonal. The finite upper bound from the larger windows cannot be imposed on all small cutoffs.

## The full progression through 2,147,483,647

The separate program `check-form-shells.cjs` assigns the two quadratic-form coefficients to the primes 1 modulo 12. It uses a two-bit sieve, counts each change at $p$ or $2p$, and bounds the signed score from above and the sum of squares from below. The common factor of 8 cancels. The logarithm grid uses a directed integer series with a geometric tail bound. Every squared integer and running sum is checked for exact representation. Ratio comparisons use big integers. The reported upper bounds for $(S_m)_+^2/D_m$ apply when $D_m>0$. Both quantities vanish when $D_m=0$.

| Integer cutoff range | Constant states tested | Upper bound | First state with this rounded upper bound |
|---:|---:|---:|---:|
| 46–1,048,575 | 15,554 | 6.991 | 673 |
| 1,048,576–254,803,967 | 2,629,194 | 1.947 | 133,804,273 |
| 254,803,968–2,147,483,647 | 17,288,105 | 1.271 | 1,186,326,241 |

In `SignedPrimePairSupport.lean`, any positive peak at any $H\ge1$ on this residue class requires $(S_m)_+^2>7D_m$. For $H<3$, the only nonzero pairs at distance at most $H$ are diagonal, so positivity forces $S_m^2>(4H+3)D_m$. For $H\ge3$ the general bound already suffices. Thus no shell in this finite form calculation contributes for any positive integer separation. The archived degree-24 cubic comparison covers primes from 262,144 through 254,803,968. The other ranges rely on the form calculation alone. These finite programs are separate from Lean's abstract implications.

## Twice-square blocks and the abelian base

Use the **prime-only** signed mask from `SignedPrimePairReadings.lean`. Write $R_f$ for its Tau Ceti Riesz reading. For positive integers $n$ put
$$
C_f(n)=R_f(2n)/(2n)-R_f(n)/(2n),\quad
\Delta_k=C_f(k^2)-C_f((k-1)^2).
$$
The two even and odd shell terms have the same half-cutoff. Pairing them and telescoping gives
$$
\Delta_k=\sum_{m=2(k-1)^2}^{2k^2-1}\frac{S_m}{m(m+1)}.
$$
Thus four Riesz evaluations recover a **signed weighted mean** after division by $1/(2(k-1)^2)-1/(2k^2)$. A high mean forces at least one high shell and hence an actual Liu suffix discrepancy there.

For $k=\lfloor\sqrt{m/2}\rfloor\ge2$, assign the mean of the preceding block to $m$. Retain the original score below 8. With $D=d_B+d_L$, $0\le U\le V$, the error in the positive area at exponent $1/2$ is at most
$$
(1/2+(16DV)^2)(V-U).
$$
The error is polynomial in $U$ at a fixed relative width. The original and block cofinal area conditions are equivalent. Their failure means that one exponent in $(0,1/2)$ exceeds its budget on **every sufficiently late** window for each fixed positive relative width. The start threshold may depend on the width.

### The open estimate

For each required field and each $0<\kappa<1/2$, seek some fixed $\delta>0$ and arbitrarily large $U$ such that, with $V=(1+\delta)U$,
$$
\sum_{k\in I(U,V)}12k[\Delta_k]_+ \le e^{\kappa U}.
$$
Here $I(U,V)$ is the set of distinct block indices of the integer cutoffs in the window. The estimate suffices for the supplied ERH statement. Equivalently, bound the signed sum over **every subset** of $I(U,V)$ with the same budget and the same chosen window. The subset of positive increments attains the maximum. The estimate itself remains open.

The finite script `check-block-cancellation.py` tests the cubic labels $8(1-\#\{x\bmod p:x^3=x+1\})$ on primes $p\equiv1\bmod 12$. The exact rational log enclosures for $k=21,22,23$ give weighted net change between $-4.180$ and $-4.179$ and positive variation between $3.132$ and $3.133$. The script checks the formula by both direct and compressed summation. This calculation is independent of the abstract Lean proofs.

### What remains if a field resists this estimate

Alpöge's Dirichlet theorem supplies Dedekind RH for the maximal abelian subfield $B$. Its mixed-theta continuation is nonzero throughout $1/2<\Re w<1$. Division by that continuation preserves zeros of the upper-field continuation there. The theorem `supplied_erh_iff_remaining_fields` limits the remaining relative nonvanishing test to nonabelian overfields with persistent block excess, many peak cells and no distant-pair budget, on $1/2<\Re w\le7/8$, $\Im w\ge0$. Failure of a sufficient arithmetic test alone gives no zero.

| File suffix | Checked content |
| --- | --- |
| Motion | Shell displacement and area transfer |
| Riesz | Four endpoint readings, block mean and Liu suffix witness |
| Blocks | Twice-square comparison, two-way transfer and negation |
| Variation | Sufficient positive variation estimate |
| BlockERH | Supplied target and same-field failure implications |
| Grounding | Abelian base nonvanishing and residual field equivalence |
| Selection | Exact equivalence to uniform signed subset tests |

### Windows replay

The native plan has 23 modules with 115 named checks. The hosted arithmetic lane additionally checks Motion, while the full link uses the native checkpoint. The launcher copies the separate GRH and Liu parts of the New namespace into a fresh output directory, rejects conflicting files and records hashes. Allow about 1.2 GiB of extra disk for this copy. Run one instance at a time. The optional `--check-plan` and `--check-paths` switches check the source plan and native checkpoint layout respectively. Neither switch performs kernel replay.
