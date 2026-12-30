# Numeric arithmetic inside the tensor separator

28 December 2026. Independent written comparison on Lean 4.37.0 sources. The existing replay and graph checks are in section 6. The smaller bounds, schedules and circuit constructions below have **not** been replayed in Lean.

## 1. A short theorem replacement, preserving all seven fields

For the [Graded.Numeric interface](../../L37/port-source/work/OAI/NumberTheory/Transcendence/Tensor/Diagonal/SeparatorGraded.lean#L228), put `F=b.fuel n` and `F₀=b.fuel 0≤F`. Keep the original natural-number magnitude promise **inclusive**, `x(s)≤2^F`. The exact costs used by [Numeric.assemblyStep](../../L37/port-source/work/OAI/NumberTheory/Transcendence/Tensor/Diagonal/SeparatorNumeric.lean#L28) with the present [NDigits API](../../L37/port-source/work/OAI/NumberTheory/Transcendence/Tensor/Diagonal/DSLArithmetic.lean#L361) are as follows.

| Field | Magnitude or length | Cost used before weakening |
|---|---|---|
| fin | `r=clog₂ k≤F₀` | [fast_fin](../../L37/port-source/work/OAI/NumberTheory/Transcendence/Tensor/Diagonal/DSLArithmetic.lean#L493) costs `3(r+3)` at grade 1 |
| val | `x.val<k≤2^F` | F, no new grade |
| add | sum ≤ `2^(F+1)` | `(F+3)(2F+2)` |
| scale | `k≤2^F₀` and product ≤ `2^(2F)` | `(2F+2)(7F+6)` with multiplier cost 0 |
| lt | both arguments ≤ `2^F` | `(F+3)(2F+3)` |
| le | same | `(F+3)(2F+3)+1` |
| eq | same | `(F+2)(2F+2)` |

The [scout's fourth-power estimate](FirstSuppliers.md#direct-tensor-producer) works including the extra gate. The exact maximum of the last five displayed formulas is `P(F)=14F²+26F+12` for `F≥1`. No extra gate is required on scale. For a **single strict product bound** covering the le branch, with `u=F−16≥0`,

\[
 F^3-(2F+2)(7F+6)-1 = u^3+34u^2+294u+83 .
\]

Thus `xy+1≤F³` for `x≤2F+2` and `y≤7F+6` from **16** onwards. At 15 even scale costs 3552 versus 3375. The least uniform integer multiple of `F²` for these formulas on `F≥4096` is **15**. Even the old [cost helper](../../L37/port-source/work/OAI/NumberTheory/Transcendence/Tensor/Diagonal/SeparatorNumeric.lean#L14) with `x,y≤32F` needs just `1024F²<F³`. The existing `Budget.pow'` accepts exponent 3. For a drop-in replacement keep the public theorem name, use `h.digits` for the private `Amount.nd`, and use the cubic estimate or the exact five bounds. The existing public budget still jumps by **32**.

At F=4096 the five cost numbers are 33,587,206, 234,987,532, 33,591,305, 33,591,306 and 33,579,012. A bit-length bound does not by itself pay for producing the bits.

## 2. How far the original arithmetic model goes

[The DSL](../../L37/port-source/work/OAI/NumberTheory/Transcendence/Tensor/Diagonal/DSL.lean#L42) gives constants free and one arbitrary Boolean output of arity ≤ `max 4 w` per step. [Makes.keep, trans and union](../../L37/port-source/work/OAI/NumberTheory/Transcendence/Tensor/Diagonal/DSL.lean#L260) permit reuse. Digits and Easy certify each requested bit separately. [Low](../../L37/port-source/work/OAI/NumberTheory/Transcendence/Tensor/Diagonal/DSLArithmetic.lean#L34) certifies a whole block at once. Keeping this distinction gives three improvements.

**Triangular multiplication.** In [Low.mul](../../L37/port-source/work/OAI/NumberTheory/Transcendence/Tensor/Diagonal/DSLArithmetic.lean#L154) the two blocks are materialized once. At length j the shifted recursive product costs the previous bound, `mask` costs j and [add](../../L37/port-source/work/OAI/NumberTheory/Transcendence/Tensor/Diagonal/DSLArithmetic.lean#L133) costs `2j`. The exact recurrence in that proof is `T(0)=0` and `T(j)=T(j−1)+3j`. Hence replace `3n²` by `3n(n+1)/2`. With the original signed padding `n=2F+2` this lowers scale to `nF+3n(n+1)/2=8F²+17F+9`. This preserves the algorithm, widths and bit conventions. The integer identity `2T(n)=3n(n+1)` avoids division in the induction.

**Endpoint-safe unsigned arithmetic.** Each input at most `2^F` needs F+1 bits. A carry scan for one requested sum bit uses at most F+1 applications of [Bit.map₃](../../L37/port-source/work/OAI/NumberTheory/Transcendence/Tensor/Diagonal/DSLLogic.lean#L74), each charging `2F+1` including the two fresh inputs. For bit F+1 return the final carry. Higher bits are zero. The low-to-high comparison state keeps the previous relation on equal bits and overwrites it on unequal bits, initialized false for < and true for ≤. For equality update by conjunction with equal bits. This pays **`G(F)=(F+1)(2F+1)`** for each of add, lt, le and eq. For `Codec.fin k`, [range_fin](../../L37/port-source/work/OAI/NumberTheory/Transcendence/Tensor/Diagonal/DSLArithmetic.lean#L488) is comparison of the r raw bits with a constant. Cost r suffices and is minimal for Fast by its length clause. Handle `k=0` by constant false and `k=2^r` by constant true, including `k=1`. This even permits fin at grade 0.

**Constant scale.** Handle 0 and exact powers of two by zero or bit routing, including `k=2^F`. Otherwise `k<2^F`. Gather the F+1 input bits once at cost `F(F+1)`. For plain binary Horner, the highest digit just copies x. Each proper prefix `⌊k/2^i⌋x` fits strictly below `2^(2F−i)`. Its addition costs at most `2(2F−i)`. In the worst case `0≤i≤F−2`, giving a total at most `4F²−2`.

To bring scale below G use base 64. Build the 31 odd multiples `3x,5x,…,63x` in order, each from the previous one plus `2x`, at cost at most `62(F+6)`. All fit in F+6 bits since `63·2^F<2^(F+6)`. Even multiples are free shifts. With `h=⌈F/6⌉` the top window is a copy. At lower position i use width `2F−6i`, again from the strict prefix bound. The total is at most

\[
 F(F+1)+62(F+6)+(h-1)(4F-6(h-2))
 \le \tfrac32 F^2+65F+372 < G(F)\qquad(F\ge4096).
\]

This uses `h−1≤F/6` and `h−2≥F/6−2`. At F=4096 the triangular, windowed and G bounds are 134,287,369, 25,422,872 and 33,566,721. These are sufficient wire counts. One would need new Low and NDigits lemmas to use them.

**Why the leading 2 is useful.** A written lower-bound argument for the generic DSL takes `w=4` and grade zero. Use independent input coordinates in `2F` disjoint groups of `3F+1` bits. The F low bits of each of two numbers are the parities of their corresponding groups, all higher bits zero. Each bit costs F four-input gates by folding in three new bits per step. Equality depends on all `2F(3F+1)` coordinates, as is seen by flipping one coordinate from the all-zero input. A single output of k such gates can depend on at most `3k+1` input coordinates. Trace the necessary outputs backwards, replacing one by at most four on each step. The resulting lower count is `2F²+⌈(2F−1)/3⌉`. Thus G matches the leading term for the **generic** per-bit promise. The concrete separator has much wider gates and raw coordinates.

## 3. Which grade changes actually reduce the schedule

[Budget](../../L37/port-source/work/OAI/NumberTheory/Transcendence/Tensor/Diagonal/SeparatorGraded.lean#L20) requires `F≥4096` and `F_next≥F^32`. [SeparatorMeso](../../L37/port-source/work/OAI/NumberTheory/Transcendence/Tensor/Diagonal/SeparatorMeso.lean#L25) uses `base=10^24`, `fuel n=B(base·32^n)`, first recognizing the alphabet at grade 8, then input at 9, round input 11, header 12, masked row 14, weight 24, sum 28, round 31 and final test **34**. [Scale](../../L37/port-source/work/OAI/NumberTheory/Transcendence/Tensor/Diagonal/Scale.lean#L35) has `B(i)=2^(iT)`. Thus [mesoBudget](../../L37/port-source/work/OAI/NumberTheory/Transcendence/Tensor/Diagonal/MesoSpec.lean#L70) `B(10^100)` already covers `B(10^24·32^34)`. A new proof of Numeric alone changes no grade or chosen fuel value.

**Regrouping while retaining the old Numeric.** In [SeparatorFast](../../L37/port-source/work/OAI/NumberTheory/Transcendence/Tensor/Diagonal/SeparatorFast.lean#L82) balance add4 into two pairs at grade `n+2`. In [counts](../../L37/port-source/work/OAI/NumberTheory/Transcendence/Tensor/Diagonal/SeparatorFast.lean#L144) group `earlier ∧ (targetMatch ∧ headMatch)`, giving 18 instead of 19. The chosen indicator then costs grade 20 after the conditional and weight 22. The [read](../../L37/port-source/work/OAI/NumberTheory/Transcendence/Tensor/Diagonal/SeparatorFast.lean#L117) grade remains 18, its sum 20, and the subtree equality becomes 24. Group it with `parentTest ∧ (base ∧ agree)` to obtain 25. Universal stats cost 26. Group the [round](../../L37/port-source/work/OAI/NumberTheory/Transcendence/Tensor/Diagonal/SeparatorFast.lean#L200) as `sums ∧ (agree ∧ eqs)`, where eqs stays 24, giving 27. Distribute the [last universal conjunction](../../L37/port-source/work/OAI/NumberTheory/Transcendence/Tensor/Diagonal/SeparatorFast.lean#L228) over round tests and transition equalities. The universal round branch costs 28, the other branch with the initial equality at most 12. The final grade is **29**. Use Query.congr for these logical changes. The existing proof shape without regrouping remains valid at 34.

**Changing the budget law.** Cubic growth covers [repeat_cost](../../L37/port-source/work/OAI/NumberTheory/Transcendence/Tensor/Diagonal/SeparatorGraded.lean#L87) unchanged. For a sharper transition `P(F)` or `G(F)`, specialize that lemma at its actual uses. [Access.eq](../../L37/port-source/work/OAI/NumberTheory/Transcendence/Tensor/Diagonal/SeparatorGraded.lean#L181) needs at most `F(2F+2)` by [Easy.eq](../../L37/port-source/work/OAI/NumberTheory/Transcendence/Tensor/Diagonal/DSLLogic.lean#L395), and arrays and quantifiers need `F(F+1)`. All fit G, as do `4096F` and `3F+1`. The old universal repeat lemma allowed `F·F²`, so retaining that exact statement would lose this improvement. The finite index checks use four ports, [1024 trials](../../L37/port-source/work/OAI/NumberTheory/Transcendence/Tensor/Diagonal/SeparatorDecision.lean#L25) and [3074 stats](../../L37/port-source/work/OAI/NumberTheory/Transcendence/Tensor/Diagonal/SeparatorRound.lean#L181). The scalar thresholds of 5 or 16 do not replace these checks.

Let `R=B(10^20)`, `M=2^R`, `Z=10^902 T`, `Q=2^Z` and `t=4096·10^905 T`. For [cheap](../../L37/port-source/work/OAI/NumberTheory/Transcendence/Tensor/Diagonal/SeparatorMeso.lean#L25), the least initial fuel meeting the explicit room constraints is `F₀=R+3` because `4M+1=2^(R+2)+1`. The other conditions `Z+10≤F₀` and `t+1≤F₀` follow from `T>10^5000` and `T^far<2^T`. For height `j≤34` these sufficient upper indices of B follow.

| Growth law | Index covering fuel j using `F₀=R+3` |
|---|---|
| Original `F^32` | `10^20·32^j+1` |
| Cubic `F³` | `10^20·3^j+1` |
| Exact existing numerical costs P, or G with the new arithmetic | `10^20·2^j+1` |

For the last row `F_next≤15F²` gives `F_j≤(15F₀)^(2^j)`. Absorb the small constant in one extra B index because `F₀≤2R` and `5·32^34<T`. This describes alternative witnesses, not a modification of the shared files.

## 4. A direct route to the exact bit budget for this codec

For these concrete data there is a larger gain available **inside the same Makes model** by bypassing the generic arithmetic grades. This is a proposed circuit proof, with the order of gates and explicit bounds below. It keeps the [separator scheme](../../L37/port-source/work/OAI/NumberTheory/Transcendence/Tensor/Diagonal/SeparatorConstruction.lean#L69), shrink `B(2·10^900)`, size cap `B(10^950)`, t rounds, Q, all trials and statistics, and the actual [label codec](../../L37/port-source/work/OAI/NumberTheory/Transcendence/Tensor/Diagonal/SeparatorFast.lean#L43).

The column lengths are exactly R for a name, R+1 for `Fin(M+1)`, R+3 for `Fin(4M+1)` and 2 for a port. A row uses `3R+8`, a header `1027R+4`, a round `10249R+24596`. Thus the exact alphabet length is

\[
 L=(10250t+1)R+24596t .
\]

The environment length is `5(R+L)+8` by [len_env](../../L37/port-source/work/OAI/NumberTheory/Transcendence/Tensor/Diagonal/MesoSpec.lean#L60). This is an input, so its raw bits cost zero. The key is a coordinate projection. [Fast](../../L37/port-source/work/OAI/NumberTheory/Transcendence/Tensor/Diagonal/DSL.lean#L91) requires `L≤k` and separately a membership test on every raw string. The test for the separator conditions acts on encoded environments. Confusing these domains would skip a requirement.

Even with the existing generic [fast_fin](../../L37/port-source/work/OAI/NumberTheory/Transcendence/Tensor/Diagonal/DSLArithmetic.lean#L493), [Fast.prod](../../L37/port-source/work/OAI/NumberTheory/Transcendence/Tensor/Diagonal/DSLLogic.lean#L545) and [Fast.pi](../../L37/port-source/work/OAI/NumberTheory/Transcendence/Tensor/Diagonal/DSLLogic.lean#L583), the recognizing cost alone can be bounded directly by `(13324t+1)(u+1)+2t+1` for `u=3(R+6)`, using the common bound u on each finite field codec. The following sharper approach fits both tests within L.

### Column arithmetic as bounded carry states

All numerical predicates here reduce to one or two signs of signed sums of at most 16 selected binary words, each coefficient at most 1024 in absolute value, plus a constant of magnitude at most 4. A fixed comparison threshold can instead be a constant word. The shift by Z for Q and by Z+10 for 1024Q is pure wiring. Use zero-extended words of length `2R` since `Z+13≤R`. Negative signs are in the coefficients. The words themselves are nonnegative.

* [Round.loadOf and counts](../../L37/port-source/work/OAI/NumberTheory/Transcendence/Tensor/Diagonal/SeparatorRound.lean#L27) compare two shifted degrees plus volumes, names and targets. [Hit](../../L37/port-source/work/OAI/NumberTheory/Transcendence/Tensor/Diagonal/SeparatorDecision.lean#L29) compares `1024·below`, `k·deg` and `1024·(below+mass)` with `0≤k<1024`. [Pick](../../L37/port-source/work/OAI/NumberTheory/Transcendence/Tensor/Diagonal/SeparatorDecision.lean#L115) only compares the same load to a shifted eligible total and combines flags.
* For each port first compute the [block-mask selector](../../L37/port-source/work/OAI/NumberTheory/Transcendence/Tensor/Diagonal/SeparatorBlock.lean#L33), then the [parent](../../L37/port-source/work/OAI/NumberTheory/Transcendence/Tensor/Diagonal/SeparatorTree.lean#L48) and send flags. Replace choice of parent by four implications as in the source. The [subtree check](../../L37/port-source/work/OAI/NumberTheory/Transcendence/Tensor/Diagonal/SeparatorTree.lean#L382) compares self with up to four gated reads and the weight. Each read chooses between the own field, the neighbour field and zero, using the mask and send flags. At most eight source words for these four reads are needed. The [weight](../../L37/port-source/work/OAI/NumberTheory/Transcendence/Tensor/Diagonal/SeparatorRound.lean#L49) is 1 or the sum of four already computed indicators. Its contribution fits in the initial constant, chosen by these flags. At most 16 control bits suffice for any such comparison. There is no need to write a masked copy of an entire large word.
* For recognition on arbitrary strings, test each field against its finite range independently. Products and arrays concatenate coordinates. In particular `M+1` and `4M+1` are **not** powers of two. Keep their endpoint checks. The per-round logical test is exactly the conjunction in [Block.Test](../../L37/port-source/work/OAI/NumberTheory/Transcendence/Tensor/Diagonal/SeparatorBlock.lean#L129) and the [initial and successive equalities](../../L37/port-source/work/OAI/NumberTheory/Transcendence/Tensor/Diagonal/SeparatorConstruction.lean#L15).

Take stripe length `r=2^44`, dividing `2R`. Scan from the least significant end. The carry state starts at the signed constant and updates by

\[
 c_{i+1}=\left\lfloor\frac{c_i+\sum_j a_j x_{j,i}}{2^r}\right\rfloor ,
 \qquad 0\le x_{j,i}<2^r .
\]

Here the control flags may select coefficients or the initial constant. The invariant is the floor of the scaled partial signed sum. Its range is `[−16384,16384]` because the total absolute coefficient is at most `16·1024`. Sixteen bits encode this range. The last state is negative exactly when the full expression is negative. Equality tests both signs, avoiding a lost remainder at zero. Each new state bit is a Boolean function of at most `16r+32≤2^49≤s.mesoWidth` raw stripe, control and preceding state bits. Use [Makes.step](../../L37/port-source/work/OAI/NumberTheory/Transcendence/Tensor/Diagonal/DSL.lean#L48) for each output and retain the earlier bits. The sign flag can be built in one further gate. A comparison including equality therefore costs at most `2·16·(2R/r)+8≤R/2^36`. A standalone logical gate fits this same generous unit. This argument relies on the DSL explicitly ignoring truth-table size, and gives no comparable bound for a model that charges for listing them.

### Explicit accounting

Counting a scalar comparison or individual Boolean connective as one unit, including folds over finite sets, the following deliberately loose ledger suffices.

| Per round | Upper units | Counting rule |
|---|---:|---|
| Header agreement, root and mask flags | `2^14` | Four ports, each with at most 1027 field equalities, their conjunction and implication |
| Weight, tree and sum tests | `3074·2^10` | Per stat four weight choices, four masked depth tests and ties, four sends, subtree and total checks. Even 32 units per port per one of these six families plus 256 for combining gives 1024 |
| Hits | `1024·2^5` | Two implications, zero and fallback, two interval relations and combining |
| Pick | `8·1024²` | Even with a fresh comparison, implication and conjunction for each ordered pair. The outer 1024 branches each take fewer than 16 extra units |
| Volume, degree, transition, initial and outer folds | `2^16` | Includes the final conjunction over rounds, charging one step per round |

The sum is 11,651,072, less than `2^26`. Recognition separately uses at most `2^16(t+1)` units, since each round has `1027+3074·4=13323` finite fields plus the path names. The per-test bound is consequently at most `(t+1)R/1024≤L`. For these gates one would have to build the state steps and compose their signals explicitly. Merely applying the current per-bit lemmas iteratively would charge again for shared flags.

It follows on this written construction that **k=L is sufficient and minimal for this fixed codec**, by the length clause alone. Moreover

\[
 B(10^{20}) < L \le 2^{16}tR \le B(10^{20}+1).
\]

Indeed `t≤T²`, `2^16·T²≤T³<2^T`. Hence `10^20+1` is the least **integer B index** for a uniform bound of this form, with no change to the alphabet. The next subsection allows a change of codec. The direct route can supply HasMeso without Numeric by weakening its three certificates to the existing `mesoBudget`. It still uses the DSL, the separator combinatorics and the tensor diagonal.

### An exact shorter encoding of the same alphabet

There is a further option if the [codec field of MesoScheme](../../L37/port-source/work/OAI/NumberTheory/Transcendence/Tensor/Diagonal/MesoSpec.lean#L82) may change. Keep every actual label, key, test, trial and statistic. The label is the full product type in [SeparatorConstruction](../../L37/port-source/work/OAI/NumberTheory/Transcendence/Tensor/Diagonal/SeparatorConstruction.lean#L11), [Round.Label](../../L37/port-source/work/OAI/NumberTheory/Transcendence/Tensor/Diagonal/SeparatorRound.lean#L159) and [Block.Label](../../L37/port-source/work/OAI/NumberTheory/Transcendence/Tensor/Diagonal/SeparatorBlock.lean#L127), including tuples that fail its separate test.

In every round, exactly `2+2·3074=6150` fields have one additional legal value beyond a full binary word. They are the volume, the degree and both totals of each row. Their ordinary lengths are R or R+2. Let `D=6150t` and `L₀=L−D`. All ordinary tuples already supply `2^L₀` distinct labels, and at least one extra label uses an endpoint. Consequently any injective binary codec needs **at least `L₀+1` bits**. Here `D≤T³<2^T<R`. The following injection attains the bound.

1. Reserve one global flag. Retain every ordinary coordinate, choosing the first volume word (length R) as slot 0 among the D exceptional fields. If no endpoint occurs, write flag 0 and all ordinary contents unchanged.
2. Otherwise write flag 1. Store the nonempty D-bit mask of endpoint positions in slot 0, padded with zeros. If slot 0 itself is exceptional, zero every other flagged field. If slot 0 is ordinary, put its R ordinary bits in the first flagged field instead, zeroing that field's unused high bits and every other flagged field. Unflagged fields other than slot 0 stay unchanged.
3. Decode the mask first when the flag is 1. Each marked coordinate is its own allowed endpoint. Recover slot 0 from the indicated carrier if needed. Recognition checks the nonempty mask, padding and zero rules. There are no constraints on a flag-0 string. This is both a left inverse and a test of the exact image.

The extra checks still fit the new length. When the flag is 1, form the OR of slot 0's padding and the OR of the low R bits of each other exceptional slot. This costs at most DR gates. The final predicate takes at most `4D+2≤w` bits including the mask, flag, those ORs and at most two high bits per slot. Thus the membership cost is at most `DR+1≤L₀+1`, including arbitrary invalid strings. For the environment recover slot 0's R low bits once per label using at most `2D+2≤w` input bits per gate (mask, flag, ordinary bit and possible carriers), costing at most `5R`. Other words are read directly or replaced by their known endpoint using the flag and one mask bit per source word inside the stripe gates. Allow `16r+64≤w` inputs per such gate. These controls handle even the case where a filler value is present in another field. The test cost is at most `5R+(t+1)R/1024≤L₀+1`. The key projection stays free. Therefore the proposed **least simultaneous bit and gate allowance over codecs of this same alphabet**, at the specified w, is

\[
 L-D+1=(10250t+1)R+18446t+1 .
\]

The saving over the original fixed codec is exactly `6150t−1` bits. The least B index remains `10^20+1`. A smaller alphabet or a different representation of valid configurations only would be a different optimization problem. This packing argument and the stripe circuits require formalization.

## 5. What reaches Phase A, ERH and Prime Orb

[HasMeso.assemblyStep](../../L37/port-source/work/OAI/NumberTheory/Transcendence/Tensor/Diagonal/SeparatorMeso.lean#L81) returns [MesoScheme](../../L37/port-source/work/OAI/NumberTheory/Transcendence/Tensor/Diagonal/MesoSpec.lean#L82) already weakened to budget `B(10^100)` at width `B(1000)`. [PhaseASpeed.row_fast](../../L37/port-source/work/OAI/NumberTheory/Transcendence/Tensor/Diagonal/PhaseASpeed.lean#L53) and [fastA](../../L37/port-source/work/OAI/NumberTheory/Transcendence/Tensor/Diagonal/PhaseASpeed.lean#L90) pay for the scheme again inside the much larger [Soup.FastA](../../L37/port-source/work/OAI/NumberTheory/Transcendence/Tensor/Diagonal/SoupFast.lean#L99) bound `B(10^200)`. [PhaseA.final](../../L37/port-source/work/OAI/NumberTheory/Transcendence/Tensor/Diagonal/PhaseA.lean#L125) keeps the compression threshold T that it obtained, and [Final.PhaseA](../../L37/port-source/work/OAI/NumberTheory/Transcendence/Tensor/Diagonal/Final.lean#L22) exposes an existential threshold. The two cuts still use the same scale, host and final input.

The earlier [RecoveryERH matrix argument](../../L37/revision-work/verification/cylinder-channels/comparison/axis/collision/radix/phase/recovery/RecoveryERH.lean#L33) and current [OrbFoundation](../orb-arithmetic27/OrbFoundation.lean#L190) both explicitly pass Numeric into HasMeso. Orb then uses the matrix obstruction to supply [price_exists and price_pair](../orb-arithmetic27/OrbInput.lean#L18). No numerical separator allowance crosses that obstruction. In particular the tensor scale `T,B,N` and the tensor coefficient `Q` are separate from the prime scale `b,m,N` and `DigitPrime Q` in [Height.md](Height.md). A better bit budget alone gives **no derived decrease** in prime q, seed height, carry fee, precision I or sufficient Orb slots. To expose a numerical gain past the separator would require tightening the later Phase A fit and then an effective bridge through the existential obstruction and price laws. Replacing the one theorem leaves its dependencies on the original budget and arithmetic DSL. Bypassing Numeric by direct circuits still leaves [PhaseASpeed’s separate DSLArithmetic import](../../L37/port-source/work/OAI/NumberTheory/Transcendence/Tensor/Diagonal/PhaseASpeed.lean#L4). Replacing the DSL itself would additionally require a checked translation to the Makes witnesses or a new downstream graph construction.

## 6. Evidence and reproducibility

The local [source map](../../L37/port-source/source-map.tsv#L3631) and SHA-256 matched SeparatorNumeric.lean at `bec091cecb09ed03fd500b7a49cdeba24a3b3381d2865e4ff4b446c4db414717`. Its port and shared .olean bytes matched at `7a1782dbc2a74330988c3087b14365fec2076ac46b8e5393eb400a4ff0889753`. The [existing supported replay](ReplaySupported.log) records 78,657 safe declarations and 29 already upstream on [Lean 4.37.0](ReplaySupported.receipt.json). I verified the [graph fingerprint](supported/sealed.json) and followed the actual zero-based dependency indices from [the exporter](ReplaySupported.lean#L24). The [Numeric row](supported/graph.tsv#L46928) has one direct consumer in that graph, [matrix_obstruction](supported/graph.tsv#L58586). The reverse closure has 122 rows including Numeric. Four of the five replay roots reach it, namely ByOrbit, ByFirst, ByDigits and Sharp.FromChannel.chebotarev. The two-input Cylinders.orbit_paid does not reach it. The later [Sampling imports](step-Sampling/imports.tsv#L2031) also show OrbFoundation as the direct importer.

The engine's standalone SeparatorNumeric lookup did not expose this upstream declaration under erh437. The full live437 audits from Orb roots at revision `6c6c7ba1b2ac4c67177182e89e60d77738c57b0b845447ba709240e37f4c7d35` did. Reproduce with `research.ps1 audit <root> --label live437 --max-nodes 400000 --depth 300 --forbid OAI.NumberTheory.Transcendence.Tensor.Diagonal.Graded.Numeric.assemblyStep sorryAx`. I used forbid as a path probe. Results were graph-complete, untruncated, zero missing and only propext, Classical.choice and Quot.sound.

| Root | Reached excluding root | Numeric path |
|---|---:|---|
| OrbArithmetic.ByOrbit.statement | 172,480 | control → no_excess → price_pair → price_exists → matrix_obstruction → Numeric.assemblyStep |
| OrbArithmetic.Cylinders.orbit_paid | 117,051 | absent |
| OrbArithmetic.Half.inputs | 68,152 | absent |

These are loaded graph checks. The [existing axiom report](supported/axioms.tsv#L423) covers the original obstruction and price pair. I checked the small integer arithmetic for the displayed cost formulas and the ledger in memory. A toy packing check at ordinary widths (3,5,5) verified injection, decoding and exact image recognition over all 9,801 labels and 16,384 strings. A three-stripe, radix-four carry check covered all 36,864 cases of 1023x−1024y+c with x,y in 0,…,63 and c in −4,…,4. These are finite checks only. No altered Lean supplier, sharper numerical statement or new circuit was built during this review.

