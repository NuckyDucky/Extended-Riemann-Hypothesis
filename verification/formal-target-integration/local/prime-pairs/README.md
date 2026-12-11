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

The Windows workflow reuses the SHA-256 checked Step 5 suppliers and mathlib pin. It compiles Cells, Area, Distance and Energy, then six compositum dependencies. The hosted packet omits the TenthPass and Tau Ceti environments. The script copies the unmodified shared declarations through `field_of_pairs`, `far_to_pairs` and `tower_and_sextic_of_restricted` into `HostedSharedPairs.lean`. This generated source is included in the evidence. A separate strip proof uses the mixed-theta factorization directly. Hosted replay covers precisely the modules listed in its receipt.

For the complete pole-removed target use the full local Lean 4.35 environment. Build LiuTauCetiCeiling, Cells, Area, Distance, Energy, ERH, Readings, Endgame and Tower in that order. The first item is the existing Liu–Tau Ceti bridge. All remaining filenames have the prefix `SignedPrimePair`. The linked entry points are `FieldTarget.PrimePairs.supplied_erh_of_distant_pairs` and `FieldTarget.PrimePairs.failure_forces_distant_pairs`. The arithmetic premise is explicit in the former.

The Ubuntu job builds the repository's C++ scanner up to 254803968, checks its archived SHA-256 after line-ending normalization and compares the complete output of `node check-pair-windows.cjs scan.tsv actual.json` to the checked-in JSON. This tests the arithmetic on the scanner's labels separately from the Lean replay.
