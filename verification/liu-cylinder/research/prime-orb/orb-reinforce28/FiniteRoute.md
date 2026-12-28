# Prime Orb finite route and selector

## 1. What the physical channels measure

**Loaded Lean results.** [OrbReturns](../orb-arithmetic27/OrbReturns.lean#L117) defines the layer by `z³ = 3z² + 23` for `z = y^(3^a)`. For a layer root in a field of the indicated characteristic, [FrobeniusTower.period277 and period139](../orb-arithmetic27/OrbReturns.lean#L590) give the exact return periods. To count all the roots the source adds algebraic closure. [CompleteLevels.fixed, count, visit277 and visit139](../orb-arithmetic27/OrbReturns.lean#L790) count fixed points of `y ↦ y^(p^r)`. The population is `3^(a+1)` when the period divides `r`, zero otherwise.

| Characteristic | Period at level a | Level testing prefix length ℓ | Population there |
|---|---|---|---|
| 277 | `3^(a+1)` | ℓ | `3^(ℓ+1)` |
| 139 | `3^(max 1 a)` | ℓ+1 | `3^(ℓ+2)` |

The offset matters even at ℓ = 0. The 139 period at level zero is 3. Algebraic closure is a sufficient assumption of the population proofs. The later finite reasoning needs only the resulting pulse identities on the used addresses.

**Written reduction of the field assumptions.** At one fixed depth the `count` argument needs only the full root count at the tested level and the displayed return law for each of those roots. If the period divides the test time every root passes the filter, and otherwise the filter is empty. Thus one could substitute a field containing all the distinct roots at that level, with a proof of their cardinality. The existing `visit` declarations still have `[IsAlgClosed]`. The single-field route needs no such evidence in characteristic 139.

[ThreeLetters.act](../orb-arithmetic27/OrbReturns.lean#L433) uses `x³`, `139^x` and `277^x` on terminals `x % 3 = 1`. The integer 139 survives even when the second field is dropped. [DelayedWords.blank, full_delay and simultaneous](../orb-arithmetic27/OrbReturns.lean#L922) show why the delay is essential. The undelayed counts vanish. At length L one common delay tests every prefix ℓ ≤ L. [OrbCounts.hit, count277, count139 and normalized](../orb-arithmetic27/OrbLastMask.lean#L647) divide each natural count by its own population **before** casting to F₃. Both normalized vectors equal the unit pulse at `⌊eval/3⌋ mod 3^L`. Choosing `refWord` at address r puts the pulse at r, independently of the admissible terminal. A depth d cylinder takes L = d+1, so it probes levels d+1 and d+2.

[OrbDelay.Cyclic.observations](../orb-arithmetic27/OrbLastMask.lean#L1064) only requires those pulses for `r < 3^(d+1)`. [last_zero, act_pulse, sign_weights and auto139](../orb-arithmetic27/OrbLastMask.lean#L1146) use the measured final mask to negate the weights on precisely the first `3^d` addresses. [Cylinders.formula, parts_identify and identifies](../orb-arithmetic27/OrbCylinders.lean#L62) give the ordinary and first-sign-inverted displays and recover the word via `signed_match`. The two sides may choose different terminals depending on the entire input. They use the same packing and keep the literal tail. [Signed.two](../orb-arithmetic27/OrbSigned.lean#L20) is a separate construction that changes addressing via `Shear.readdress`.

[Single.normalized, pulse, plain_eq and turned_eq](../orb-arithmetic27/SinglePulse.lean#L41) use only the 277 field, `visit277` and `full_delay` for normalization. Forming two sums of the same retained pieces gives [Single.equal and equal_first](../orb-arithmetic27/SingleEqual.lean#L24) for every common packing and independently chosen policies. These equalities compare the totals and first reports. The stored arrays have different types. In F₃ the turned sum is the plain sum plus the first subtotal, as [Single.subtotal_eq, recover and discarded](../orb-arithmetic27/SingleSubtotal.lean#L20) show. Keeping the pieces until subtotal formation is essential. An ordinary total alone cannot in general recover it.

## 2. Exact counting and where the bits go

Write `H = 3^d`, `B = 3H`, `s = b / B` using natural division, `a = b % B` and `m = Hs = missed d b`. Then `3m+a = b`. There are n lanes. The following counts use the complete input space.

1. [Cyclic.equal_iff](../orb-arithmetic27/OrbCyclic.lean#L903) and [the kernel](../orb-arithmetic27/OrbCyclic.lean#L340) reduce equality to leaf conditions on differences. The all-zero path has difference `(u,−u,0)` and every ordinary path has `(u,u,u)`. [SignCount.local_eq, numReps, numPair, numBad, obsEq, classCount, fiberCount, maxFiber and attained](../orb-arithmetic27/OrbSigns.lean) give six classes at the distinguished leaf, seven at each of the other H−1 leaves, and a largest class of two at each. [OrbCounts.tied_words](../orb-arithmetic27/OrbLastMask.lean#L813) concerns one machine column. Its exceptional pair is a different counting problem.
2. [Spectrum.size and onto_key](../orb-arithmetic27/WidthAlphabet.lean#L40) count the product alphabet and realize every tuple by inverting the packing. [Single.same, count_first and count_both](../orb-arithmetic27/SingleBook.lean#L55) transfer this through the physical equality relation to range sizes `((6·7^(H−1))^s · 2^a)^n` and `2^(bn)` respectively. For n > 0 the [Channel.price](../orb-arithmetic27/ChannelCeiling.lean#L33) normalization gives `log(room d b)/100` and `b log 2/100`.
3. [Cylinders.first_fiber](../orb-arithmetic27/OrbThird.lean#L20) bounds every fiber by `2^(mn)`, including empty fibers. [Single.depends and exact_size](../orb-arithmetic27/SingleSharp.lean), [Single.subtotal_iff](../orb-arithmetic27/SingleFlags.lean#L42) and [keep_iff, count_keep, combine, same_first and fill_injective](../orb-arithmetic27/SingleKeep.lean#L42) identify the retained information with one first sign per triple. The hard family varies all these signs in a common first fiber. [Single.supplement, minimum, biggest and keep_price](../orb-arithmetic27/SingleOptimal.lean#L28) prove sharpness, including for arbitrary auxiliary codomains. A standalone optimal supplement costs `m log 2/100`. The difference of the two total prices is a different quantity, given by [Channel.extra_formula](../orb-arithmetic27/ChannelMargin.lean#L44).
4. [Signed.report and ambiguity](../orb-arithmetic27/OrbSigned.lean#L67) omit the short tail, paying `2^((m+a)n)`. Both physical first reports retain the tail once. For b < B there are no slots and the whole word is literal. At d = 0 the sole row is distinguished. At n = 0 the cardinalities are one, while cancellation in the price formulas requires positive n.
5. At d = 3, b = 81 and n = 1 the worst fiber has `2^27` elements. The resulting worst-case guarantee is 54 bits, while [Spectrum.operational and sizes](../orb-arithmetic27/WidthAlphabet.lean#L86) allow a selectable 75-bit dictionary and exclude a 76-bit one. Restricting the inputs to a dictionary changes the question. A large enough arbitrary alphabet alone does not implement a particular physical readout.

## 3. What a selector buys

**Loaded Lean results.** [Selector.work, best, pick and bound](../orb-arithmetic27/ResidualSelector.lean#L32) choose one minimizing j for the entire array. For finite I, k > 0 and `∀ x, ∑ j, c j x ≤ D`, summing the minimum against all k options and interchanging the finite sums gives `k · work ≤ |I| D`. I may be empty. Each block may depend on the entire input. [Selector.buy and purchased](../orb-arithmetic27/ResidualSelector.lean#L59) add the centered availability of the selector at the final site, with a single `log k / n / 100` charge. That proof uses `Channel.ceiling` and `Residual.read` and includes imported types such as `View Plane`, `ColdPrice`, `LowOK` and `IsReduction`. Neither the work bound nor purchasing a label supplies a decoder.

**Written consequence, no compilation claimed.** Suppose a finite seed space maps onto all words by z. The physical first report is free and the retained plan label `p : E → Fin k` may be arbitrary, including the minimizing choice. If a further message with M > 0 possible values completes decoding in the sense of [Residual.Plan](../orb-arithmetic27/ResidualPlan.lean), then

`2^(mn) ≤ |range p| · M ≤ k · M`.

For each member of the hard fiber, choose a preimage under z. Equal labels and messages would force equal words by `Plan.finish`. This gives the first inequality by injection. Equivalently combine [Plan.minimal](../orb-arithmetic27/ResidualMinimum.lean#L60), [Residual.peak and supplied](../orb-arithmetic27/ResidualOrdinary.lean#L36) and [units_iff](../orb-arithmetic27/ResidualCells.lean#L33). Here is a proposed specialization for a separate replay.

```lean
namespace OrbArithmetic
open Signed Cylinders Residual

theorem selector_limit {E : Type} [Finite E] {d b n k M : ℕ}
    (P : Type) [Field P] [IsAlgClosed P] [CharP P 277]
    (e : Packing d b) (t : Single.Picks d b n)
    {z : E → Words b n} (hz : Function.Surjective z)
    (p : E → Fin k) (hm : 0 < M)
    (h : Residual.Plan z p (idle _) (Single.first P e t) M) :
    2^(missed d b * n) ≤ Nat.card (Set.range p) * M ∧
      Nat.card (Set.range p) * M ≤ k * M := by
  have left := h.minimal hz hm
  rw [Residual.supplied P e t M] at left
  have right : Nat.card (Set.range p) ≤ k := by
    simpa only [Nat.card_fin] using
      (Nat.card_le_card_of_injective
        (Subtype.val : Set.range p → Fin k) Subtype.val_injective)
  exact ⟨(units_iff hm).mp left, Nat.mul_le_mul_right M right⟩
end OrbArithmetic
```

If p depends only on the first report, it is constant on the hard fiber, forcing `2^(mn) ≤ M`. The same reasoning works with any upper bound on the number of labels actually used there. [Residual.coding](../orb-arithmetic27/ResidualPlan.lean#L75) supplies a freely designed tag for `z = id` of alphabet size `⌈2^(mn)/M⌉`. This existence statement does not imply that a prescribed minimizer succeeds. A restricted input set may also lack the hard fiber. For input-dependent seeds and terminals see [Residual.restrict and plain](../orb-arithmetic27/ResidualProtocol.lean#L50) and their explicit decoding hypotheses. For packet capacities [Residual.last](../orb-arithmetic27/ResidualPacket.lean#L35) places the `3^(17r+1)` cutoff at r = 28.

**Written edge case.** Take any k > 0 and set `c j x = j.val` with a one-element index set and `D = ∑ j : Fin k, j.val`. The unique minimizing label is zero on every word, even for k as large as the hard fiber. Hence this choice satisfies the work bound yet still needs one of at least `2^(mn)` further messages. There is no tie-breaking ambiguity in this example.

## 4. Separating source imports while keeping consumers

**Proposed extraction.** Preserve public names, instance binders, source attribution and wrappers. Rebuild in a private output tree using the pinned toolchain. No files in the source tree were changed for this analysis.

1. Keep OrbCyclic, OrbReturns, OrbLastMask and OrbSigns. In [OrbSigned](../orb-arithmetic27/OrbSigned.lean#L1) replace the `OrbPrior` import with explicit Mathlib requirements. Leave OrbCylinders and OrbThird intact. The finite terms have no declaration edge to OrbPrior.
2. Move the finite body of [WidthAlphabet](../orb-arithmetic27/WidthAlphabet.lean#L22) behind a finite header. Extract [Channel.price](../orb-arithmetic27/ChannelCeiling.lean#L33) and the finite counting body of [ChannelReports](../orb-arithmetic27/ChannelReports.lean#L37). Keep implicit parameters in their present order. [SingleBook](../orb-arithmetic27/SingleBook.lean) uses the Spectrum key, size and surjection, Channel.count_by and price. Retain SinglePulse, SingleBook, SingleEqual, SingleSubtotal, SingleSharp, SingleFlags, SingleKeep and SingleOptimal in the finite branch. Preserve SingleCost and SinglePrice in supported wrappers.
3. Strip unused plane and price header variables from the five residual finite bodies listed below. Extract just `Selector.work/best/pick/bound`. Keep `buy/purchased` in the supported wrapper until its analytic interface has an independent supplier. Re-export prior imports from the supported wrappers wherever downstream modules rely on them. Define each public name once.
4. Keep all three routes as checks. [ByFirst.supply](../orb-arithmetic27/BridgeFirst.lean#L65) through [Horizon.choose](../orb-arithmetic27/HorizonChosen.lean#L39) uses depth zero and reaches `visit277` alone. [ByOrbit.paired](../orb-arithmetic27/BridgeOrbit.lean#L25) reaches both visits. [ByDigits.supply](../orb-arithmetic27/BridgeDigits.lean#L54) reaches neither visit, while retaining price dependencies. The split removes the imported support from finite proofs only. Verifying every downstream theorem requires replaying the wrappers and their dependents.

## 5. Evidence and limits

The prior search and direct source review were followed by Lean Research Engine context, type, tree, history, equivalents, gap, compare and audit queries. The loaded Lean 4.37.0 `live437` module checks for OrbCylinders and ResidualSelector reported current at revision `ff2c5e868a5d7c6f960f2439def5c4ffbb14cd2760f412c2d0d86308d59c8017`. I used full audits with depth 250 and 400000 nodes, forbidding `OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime` and `sorryAx`. All rows were complete, untruncated, with zero missing entries and both standard axiom policies passing. Only the last row reached DigitPrime. The comparison of Single.count_first and Channel.count_first had both graphs complete. The latter also reaches `visit139` and `DelayedWords.simultaneous`.

| Root under OrbArithmetic | Project names including root | Full live audit reached |
|---|---:|---:|
| Cylinders.identifies | 457 | 16181 |
| Cylinders.first_fiber | 482 | 17312 |
| Spectrum.operational | 493 | 17078 |
| Single.equal | 468 | 16278 |
| Single.count_first | 459 | 17132 |
| Single.biggest | 469 | 17910 |
| Single.minimum | 470 | 17953 |
| Single.keep_price | 466 | 24334 |
| Selector.bound | 4 | 3769 |
| Residual.peak | 475 | 17980 |
| Residual.bottleneck | 465 | 18778 |
| Selector.purchased | 2409 | 78308 |

**Independent project graph walk.** The [supported graph](supported/graph.tsv) inspected had 78807 entries and SHA-256 `d64bffacf247a87a117711e7fee3daf1afc23f43504cf1b8805609c20c65d338`. I followed zero-based row indices in its fifth column. The first nine roots close on 571 project names in 19 local modules. For a wider check I started with every safe entry from the following 21 modules.

```text
OrbCyclic OrbReturns OrbLastMask OrbSigns OrbSigned OrbCylinders OrbThird
WidthAlphabet SinglePulse SingleBook SingleEqual SingleSubtotal SingleSharp
SingleFlags SingleKeep SingleOptimal ResidualCells ResidualPlan
ResidualMinimum ResidualModes ResidualOrdinary
```

Adding `Channel.price/count_by/count_first/count_both/first_price/both_price` and `Selector.bound` gave 1144 starting entries and 1149 reachable names in 25 recorded owner modules. Neither closure contained an OAI module or name, a module from the [ported Classic list](../orb-arithmetic27/classical/sources.tsv), another external project module or an unsafe entry. The 15 omitted compiler helpers were unreachable. The five additional dependencies were `Channel.price._proof_1`, `Residual.width.eq_1` and `Selector.work/best/pick`. [The repeated-name table](supported/repeats.tsv#L2) records identical generated `Residual.width.eq_1` terms under ResidualPlan, ResidualModes and ResidualRounding. The last owner label alone introduces no new mathematical assumption.

For the 21 modules plus ChannelCeiling, ChannelReports, ResidualSelector, SingleCost, SinglePrice, ResidualSingle, BridgeFirst, BridgeOrbit and BridgeDigits, I matched source, direct import, output and log hashes against the recorded module receipts. Examples are [OrbCylinders](../orb-arithmetic27/.obj/OrbCylinders.json), [SingleOptimal](../orb-arithmetic27/.obj/SingleOptimal.json), [ResidualSelector](../orb-arithmetic27/.obj/ResidualSelector.json), their [printed axiom reports](../orb-arithmetic27/SingleOptimal.log) and the [combined axiom table](supported/axioms.tsv). These are loaded and recorded observations. They do not establish independent source provenance, check stale transitive imports or certify a new replay. The first aggregate replay attempt encountered `Half.add_mirror` outside the finite closures. Consult the lead’s [replay log](ReplaySupported.log) for any later run. I ran no builds.

## 6. Four fixed signed coordinates and one adaptive coordinate

**Independent finite calculation, 28 December 2026.** I verified these counts twice with exact integers in memory, first by translating bit sets in the full ternary space, then using antipodal pairs as below. The calculations use the existing [WidthDictionary](../orb-arithmetic27/WidthDictionary.py) and [WidthSplice](../orb-arithmetic27/WidthSplice.py) formulas. The bridge to physical totals is [Cylinders.formula](../orb-arithmetic27/OrbCylinders.lean#L62). The counts in this section have no new Lean replay.

Let Y be the full ordinary report for 81 signs at depth three. Let Z be the signed report. Coordinates are zero-based. Append the first t coordinates in the ordered list **50, 11, 9, 21** from Z. Write F for the number of distinct joint reports, U for the upper bound with any t further ternary answers, and M for the largest remaining fiber of this fixed prefix.

| t | F | U | floor(log₂ F) = floor(log₂ U) | M |
|---|---:|---:|---:|---:|
| 0 | 56324882025886525833894 | 56324882025886525833894 | 75 | 134217728 |
| 1 | 163667658978739366578162 | 164312078840751106476018 | 77 | 44739244 |
| 2 | 381831797917769415677910 | 428895433274390559872982 | 78 | 14913988 |
| 3 | 735814872194993430423426 | 898580226032078373586818 | 79 | 4972026 |
| 4 | 1233802654272095708067462 | 1474134168624143472727686 | 80 | 1657460 |

These prefixes achieve the optimal **whole dictionary bit counts**. For every positive t shown, F is strictly below U. At t = 4 the margin above `2^80` is 24876834657466533361286 distinct reports. Some report still represents 1657460 inputs, so recovery of all words could take 21 more unrestricted binary bits in the worst case. A chosen dictionary, a fixed readout for arbitrary words and an adaptive recovery tree address separate tasks. See [the existing recovery certificate](../orb-arithmetic27/READ-EIGHTEEN.md).

**Counting argument.** The number of Y reports with j ambiguous triples is the coefficient `h_j` of `z^j` in `(4+2z)(6+z)^26`. Each such fiber has `2^j` words and at most `3^t` answer strings. Therefore `U = ∑ h_j min(2^j,3^t)`. This includes adaptive queries when each row choice is a function of Y and earlier answers. A row index chosen with additional private input and transmitted to the receiver would constitute another message.

In F₃ the difference `Z−Y` equals B applied to the first 27 signs, where B is the first 27 columns of the ordinary matrix, since `−2 = 1`. Given Y, every ambiguous triple independently offers either first sign. Known signs contribute only a translation. Write A for the selected rows of B and `a_i` for column i. Starting at `S = {0}`, a singleton class leaves the support unchanged, and a double class replaces it by `(S+a_i) ∪ (S−a_i)`. Weight those branches by 4 and 2 for i = 0, by 6 and 1 otherwise. Merge identical supports, then sum their cardinalities with weights to obtain F. The second recurrence below counts all assignments in a fully ambiguous fiber by their ternary sums. Its largest count is M. Indeed any smaller ambiguous set embeds by fixing signs on the omitted indices, which only translates the sums. Two fully ambiguous first reports exist.

**One adaptive coordinate attains U at t = 1.** Rows 50, 11 and 9 have respective zero sets `{12}`, `{5,10,14,23}` and `{4,13,15,18,22,24}`. After reading Y, pick the first of these rows nonzero on any two chosen ambiguous indices, or on the only one if j = 1. At j = 0 take 50. The zero sets are pairwise disjoint, so at most two rows are excluded. One visible sign gives two answers and two visible signs give all three answers in F₃. This attains the bound on every Y fiber. A menu of two rows is insufficient. Each row misses some sign. If the missed indices coincide use that singleton ambiguity, otherwise use those two ambiguities. Neither row can reach the required number of answers.

Row 50 is the unique optimal **fixed** one-row choice by raw image size. Every row sees the distinguished sign. Only 50 misses just one ordinary sign. The 26 ordinary indices have identical weights and the answer count strictly increases with support inclusion, as witnessed by singleton ambiguity at a newly visible index. The gap from U for row 50 is `4·6^25 + 2·6^25 + 25·4·6^24 = 644419862011739897856`. The three terms count cases where 12 is the only ambiguity or is paired with the distinguished index or another ordinary index.

With row 50 first in the adaptive menu the exact worst fiber stays at 44739244. On a fully ambiguous fiber every row misses at least one sign, so all its output multiplicities are even. The largest must reach at least the next even integer above `2^27/3`, namely 44739244. Row 50 attains it. On smaller fibers at least one sign is visible whenever j > 0, bounding every answer multiplicity by `2^(j−1) ≤ 2^25`. Thus attaining the adaptive image upper bound here leaves a large worst-case ambiguity.

**Reproduction.** Use standard Python with `-B`, assertions enabled, in `work/orb-arithmetic27`. The support recurrence below uses one bit per pair `{v,−v}`, with zero in bit 0. It reaches 49311 distinct supports for the four-row prefix. The multiplicity recurrence may reverse the sign of any column because both choices are counted.

```python
from itertools import product
from collections import Counter, defaultdict
from WidthDictionary import TABLES, histogram
from WidthSplice import matrices, rank

Y,Z = matrices()
B = [r[:27] for r in Y]
assert rank(Y)==54 and rank(B)==27
assert all(tuple((z-y)%3 for z,y in zip(r,s)) == s[:27]+(0,)*54
           for r,s in zip(Z,Y))
R = [50,11,9,21]
h,_ = histogram()
def neg(v): return tuple(-x%3 for x in v)
def canon(v): return min(v,neg(v))
def add(v,w): return tuple((x+y)%3 for x,y in zip(v,w))
for t in range(5):
    V = list(product(range(3),repeat=t))
    P = {x:i for i,x in enumerate(v for v in V if canon(v)==v)}
    def bit(v): return 1 << P[canon(v)]
    A = [canon(tuple(B[r][i] for r in R[:t])) for i in range(27)]
    freq = Counter(A)
    W = {1:1}
    H = Counter({V[0]:1})
    for i in sorted(range(27),key=lambda i:(-freq[A[i]],A[i])):
        a = A[i]
        wt = Counter(len(g) for g in TABLES[i][0])
        paths = [bit(add(v,a)) | bit(add(v,neg(a))) for v in P]
        D = defaultdict(int)
        for mask,n in W.items():
            D[mask] += n*wt[1]
            out=0
            while mask:
                u = mask & -mask
                out |= paths[u.bit_length()-1]
                mask ^= u
            D[out] += n*wt[2]
        W = D
        H = Counter({v:H[add(v,a)]+H[add(v,neg(a))] for v in V})
    assert sum(W.values())==6*7**26 and sum(H.values())==2**27
    F = sum(n*(2*s.bit_count()-(s&1)) for s,n in W.items())
    U = sum(v*min(2**j,3**t) for j,v in enumerate(h))
    assert F <= U and F.bit_length()==U.bit_length()
    print(t,F,U,F.bit_length()-1,max(H.values()))
zero = [{i for i,x in enumerate(row) if not x} for row in B]
assert all(z and 0 not in z for z in zero)
assert [j for j,z in enumerate(zero) if len(z)==1]==[50]
menu = R[:3]
assert all(zero[r].isdisjoint(zero[s]) for r in menu for s in menu if r!=s)
print([sorted(zero[r]) for r in menu])
assert 4*6**25 + 2*6**25 + 25*4*6**24 == 644419862011739897856
```

## 7. The entropy floor requires a different row choice

**Independent check of [LongerRoute, ordinary and signed reports](LongerRoute.md#L115).** The two lower bounds check out for their stated reports. Fixed row 50 gives **75.57914** effective bits. The **75.5802552** bound uses a row chosen to maximize the number of visible ambiguous signs after the ordinary display. Merely attaining the largest possible image as in section 6 does not give that entropy bound.

| Report on the full 81-sign block | Exact floor of `10^12 H₁` |
|---|---:|
| Ordinary only | 74000000000000 |
| Ordinary and fixed signed row 50 | 75579140550879 |
| Ordinary and best of 9, 11, 50 | 75580163769437 |
| Ordinary and best physical signed row | 75580255201940 |
| Ordinary and a freely designed balanced trit | 75580262228548 |

**Evidence.** Run `python -I -B verify_trits.py` from this directory with Python 3.10 or later. The [standalone certificate](verify_trits.py) uses only the standard library and no file inputs. I ran it successfully with assertions enabled. It regenerates the 81 columns from the [recursive interleaving and taps](../orb-arithmetic27/OrbCyclic.lean#L813), checks that 27 two-dimensional column spaces form a direct sum of rank 54, and checks the eight sign assignments per triple. The two-element classes have opposite first signs. The [sign inversion](../orb-arithmetic27/OrbCylinders.lean#L62) gives `Z−Y = Bx` on those first signs since `−2 = 1` in F₃. I separately compared the entire regenerated matrix and signed difference with [WidthSplice.matrices](../orb-arithmetic27/WidthSplice.py#L43). Both agreed.

To count the ambiguous sets missing at least one sign in every row, inclusion-exclusion on the zero sets reduces to 548 nonzero union coefficients. I also enumerated the `2^18` candidate masks independently. Both match all 20 coefficients in [the one-coordinate calculation](LongerRoute.md#L153) and the resulting weighted exceptional mass `1064744563/17179869184`. The certificate constructs the actual positive fiber histograms first, then bounds `81−∑ r log₂(r)/2^81` with rational intervals using odd powers through 39 and a geometric remainder. It also checks the [two-trit counts](LongerRoute.md#L55) via the triple criterion and all 17550 four-column witnesses. It checks the numerical inequalities of the angular and weighted-gap arguments separately from their real-variable proofs.

### Which rows suffice

For a given ordinary report Y, let J be its set of ambiguous triples. For a row with zero set E, the visible sign count is `|J|−|J ∩ E|`. Known signs translate the output. Absorbing the nonzero coefficients into the independent signs gives the recurrence `(a,b,c) ↦ (b+c,a+c,a+b)` starting at `(1,0,0)`. Multiply by two per invisible ambiguity. At fixed J, exposing another sign averages two distinct permutations of the previous multiplicities. This strictly improves Shannon entropy and every positive order below one by strict concavity. A deterministic maximizing row therefore optimizes each ordinary fiber separately. Its index is computable from Y by the receiver.

Among 81 rows there are 73 distinct zero sets and 21 inclusion-minimal ones. The following zero-based representatives suffice to maximize coverage for every J.

```text
2 6 9 10 11 12 14 15 18 21 31 32 33 35 36 39 42 45 50 60 66
```

Every omitted zero set contains one on this list. Conversely, for a missing minimal set E take J to be its complement. This is a realizable ambiguity set, and the only rows that see all of it have exactly that zero set. Hence a menu giving the optimal entropy needs all 21 types, allowing equal-zero-set substitutions.

**Even the rounded uniform bound needs 21 types in this one-row model.** I removed all copies of each minimal set in turn while retaining every other row, including supersets. To give each reduced menu an upper bound I allowed one missed sign whenever full coverage failed, even if the menu actually missed more. The largest of these optimistic Shannon bounds was below `75.580255183`, attained as an upper estimate on removing the type represented by 36. This is below `75.5802552`. The [large-anchor frames](../../L37/port-source/work/OAI/NumberTheory/ExtendedRiemannHypothesis/Comparison/FrameExistence.lean#L26) are [good for every L ≥ 20](../../L37/port-source/work/OAI/NumberTheory/ExtendedRiemannHypothesis/Comparison/FrameExistence.lean#L156), with `u → ∞` and `0 < w−u ≤ .01`. Thus `ρ → 1`, and the effective bits converge to Shannon entropy. There are finitely many menus and the maximizing rule works for every such order. Fewer than 21 available rows cannot guarantee the rounded bound uniformly over these frames. This counts available row types. Each block reads only one signed coordinate.

For the specific three-row menu the shortfall persists even on individual good frames, conditional on the [written angular estimate](LongerRoute.md#L130). Under uniform signs j has variance `41/8`. Each positive conditional trit probability is at least `1/4` by the recurrence. Hence `log₂ r = j − I` with `0 ≤ I ≤ 2`. By the triangle inequality on centered variables, `Var(log₂ r) ≤ (√(41/8)+1)² < 11`. For t between ρ and 1, tilting the positive fibers from weights `r/N` to `r^t/S(t)` increases the density by at most `2^(27(1−ρ)) < 1.000202`. Evaluating the tilted squared deviation at the old mean bounds the tilted variance by `11·1.000202`. Since `(log₂ S)″` is this variance times `ln 2`, the secant formula gives `Hρ−H₁ ≤ (1−ρ)(ln 2)·11·1.000202/2`. With `1−ρ < .000334/31` the three-row optimum has `Hρ < 75.580205`.

### From a finite histogram to a physical board

The following is a written specialization of loaded declarations. There is no new Lean proof of the decimal bounds. The ordinary 74-bit theorem [Full.first81](../orb-arithmetic27/Width74.lean#L49) concerns `Cylinders.first` only. For the new price use the augmented report on the **entire** `Signed.Block 3`, with its codomain restricted to its actual range. [price_respects](../orb-arithmetic27/WidthBoard.lean#L25) preserves the board under this relabeling, giving the surjectivity required by [spectrum](../orb-arithmetic27/WidthSpectrum.lean#L52) and [mean_price](../orb-arithmetic27/WidthMean.lean#L57). For a PlanePrice, anchors of width u and wider width `w>u`, put `ρ=u/w`. The exact centered price is `w ln ∑ r^ρ`. Taking `N=2^81` and `L=∑ r ln(r)/N` in mean_price gives at least `[81u+(w−u)H₁] ln 2`. The finite uniform weights count all possible signs. They make no assertion about prime frequencies.

For actual paired totals use the [cylinder identity](../orb-arithmetic27/OrbCylinders.lean#L62) with the stated algebraically closed fields of characteristics 277 and 139, a fixed packing and admissible terminals. Terminal choices may depend on the whole tuple. The selected row here depends only on this block’s Y. Independent block application and the literal tail allow [pair, repeated and delta](../orb-arithmetic27/WidthBoard.lean#L39) as in [packed_bound and initial](../orb-arithmetic27/WidthBlock.lean#L70). With n positive and a [Full witness](../orb-arithmetic27/WidthMarket.lean#L31), substitute the resulting price into `Full.all` and [debt](../orb-arithmetic27/WidthAll.lean#L28). The seen lower bound is `rate(r)·ln 2·(H₁·⌊bits/81⌋ + bits%81) − loss`. The same good frame applies to every report. Obtaining the witness from `hold_all` still requires its large-scale, digit size, slot and width conditions and the supported price machinery. An arbitrary sample or restricted codebook has no such automatic inference.

At live437 revision `6c6c7ba1b2ac4c67177182e89e60d77738c57b0b845447ba709240e37f4c7d35` the engine reported `spectrum`, `mean_price`, `Full.first81`, `Full.all` and `Cylinders.formula` loaded with the three standard axioms. I matched source, direct import, output and log hashes for WidthSpectrum, WidthMean, WidthBoard, Width74, WidthMarket, WidthBlock, WidthAll, OrbCylinders, OrbSigns and OrbCyclic. See the [spectrum receipt](../orb-arithmetic27/.obj/WidthSpectrum.json), [mean-price receipt](../orb-arithmetic27/.obj/WidthMean.json), [ordinary receipt](../orb-arithmetic27/.obj/Width74.json) and [market receipt](../orb-arithmetic27/.obj/WidthMarket.json). No builds were run.
