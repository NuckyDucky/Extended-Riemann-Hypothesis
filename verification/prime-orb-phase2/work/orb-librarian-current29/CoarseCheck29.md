# Coarse charge grid and exact fixed-bin counts

Independent arithmetic comparison of [RankPacking](../orb-phase2-29/review/RankPacking.md) with [OrbCurrent29](OrbCurrent29.lean). Run `python -I -B CoarseCheck29.py`. The exact integer and rational checks passed w=2 through 128, covering 723,900 full ordered pairs and 180,956 retained pairs in 0.3951 seconds.

## Filter

Write W=w−2. Let M consist of W,W−4,… down to the last nonnegative value, with 1 added precisely when W≡3 mod 4. Retain exactly the square A×A where A={a∈[0,w] : |2a−w|∈M}. Zero occurs only once. Put ε=1 in the exceptional case and zero otherwise. The site count n=⌈w/2⌉+ε is also the exact number of occupied bins. Without the two exceptional sites the ordinary count is ⌈w/2⌉−ε. For ε=1 the added pairs number 4n−4, including four with both charges exceptional.

In full-square coordinates j=U, t=slack, set b=|2j−w| and L=w−2t. Retain a fiber exactly when both b and L are in M. Its unchanged multiplicity is (1+[j>t])(1+[w−j>t]). Thus the entire t=0 boundary of 4w pairs disappears. The coarse outer layer t=1 has 4n−4 pairs for W>0 and one for W=0. Full-square multiplicity four is attained when b<L. At b=L>0 the count is two, and b=L=0 gives one.

## Exact number using the assigned bins

Each item uses fraction 2^(-t) on both axes. With j fixed the minimum group count is the ceiling of the sum of fractions. For the full grid this is achieved by decreasing dyadic sizes, as every remaining ability to fit an item is a multiple of its size. The same rule works for the filtered grid.

For W>0 the two extreme bins b=W each have two half-load items and no tail. All other occupied bins have four half-load items and a nonempty tail, hence exactly three groups each. Ordinary tail load is strictly below 2/3. In the exceptional b=1 bins write W=4m+3. The ordinary tail is (2/3)(1−4^(−m)) and L=1 adds exactly 2·2^(−(w−1)/2)=(1/2)4^(−m). Their sum is 2/3−4^(−m)/6. The note's factor four on the exceptional last layer can therefore be halved. The 2/3 tail supremum is approached.

The total for w≥3 is **3n−4**. For w=2 the single half-load needs one group. Relative to the stated caps the savings for w≥3 are four groups at even w, ten at w≡3 mod 4, and seven at w≡1 mod 4. The factor three is necessary on every nonextreme occupied bin under this assignment. These counts do not optimize reassignment between bins or address projected ranks.

| w | Full pairs | Retained | Full groups | Filtered groups | Note cap |
|---:|---:|---:|---:|---:|---:|
| 2 | 9 | 1 | 9 | 1 | 3 |
| 3 | 16 | 4 | 14 | 2 | 12 |
| 4 | 25 | 4 | 21 | 2 | 6 |
| 5 | 36 | 16 | 28 | 8 | 15 |
| 6 | 49 | 9 | 36 | 5 | 9 |
| 9 | 100 | 36 | 60 | 14 | 21 |

At w=5 the retained sites are 1,2,3,4. All 16 interior pairs remain, including 12 involving an exceptional charge. The outer layer also has 12 pairs, eight in common with that exceptional set. Bins 1,2,3,4 have respectively 2,4,4,2 half-loads. Bins 2 and 3 each add two quarter-loads, giving exact groups 1,3,3,1. This confirms the special half-unit estimate in the note. No Lean check, rank argument or owner-source change is involved.
