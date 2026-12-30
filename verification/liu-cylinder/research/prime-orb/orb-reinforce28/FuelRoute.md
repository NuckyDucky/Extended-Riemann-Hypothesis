# Fuel after the Numeric replacement

28 December 2026. Independent arithmetic review, using the existing unsigned arithmetic and test lemmas throughout. [NumericRoute](NumericRoute.md) treats alternative circuits separately. I checked the saved receipts and replay graph. I ran no Lean builds. All tighter budgets below are written derivations for new suppliers.

## Results and scope

Put \(a=10^{20}\), \(R=B(a)\), \(M=2^R\), \(Z=10^{902}T\), \(Q=2^Z\), \(t=4096\cdot10^{905}T\). Here \(B(i)=2^{iT}\) is the [tensor scale](../../L37/port-source/work/OAI/NumberTheory/Transcendence/Tensor/Diagonal/Scale.lean#L35), \(T>10^{5000}\) and \(T^{\mathrm{far}}<2^T\). The [mesoscopic construction](../../L37/port-source/work/OAI/NumberTheory/Transcendence/Tensor/Diagonal/SeparatorMeso.lean#L63) fixes these parameters and width \(B(1000)\). Neither this Q nor this T is a Prime Orb parameter.

| What is certified or proposed | Sufficient B index | Evidence |
|---|---:|---|
| Current grade 34, prescribed fuel | \(10^{24}32^{34}\) | Source and replay. Weakened to \(10^{100}\) in MesoScheme |
| Same scalar calls, with independent bit exponents and fuel | \(7a+1\) | Written. Original left-associated add4 |
| Same arithmetic library, using NDigits.sum and five possible weights | \(4a+1\) | Written. Same separator, codecs, header rule and all trial checks |
| Alphabet recognition alone, the original finite-codec proofs | \(a+1\) | Written. Also a lower bound from this alphabet length |
| Phase A Soup.Fast with the corresponding detailed supplier | \(7a+1\) or \(4a+1\) | Written. Includes all fields of FastData |
| Concrete Phase A soup's packet length and suggested serialized bit allowance | \(a+1\) | Written. Requires retaining the concrete witness, independently of the arithmetic test cost |

The first two proposed test indices are the **least integers covering the respective displayed bills**. They give no algorithmic lower bound on the test. The savings affect the tensor separator and a possible second-cut size statement. [price_exists](../orb-arithmetic27/OrbInput.lean#L18) receives an obstruction and returns an existential price with no numerical fuel parameter.

## 1. The actual replacement and its direct consumer

[OrbFuel](OrbFuel.lean#L19) and [OrbNumeric](OrbNumeric.lean#L48) compute the cost for the local multiplier. With \(F=b.fuel(n)\), \(F_0=b.fuel(0)\) and \(r=\lceil\log_2 k\rceil\) in Nat.clog convention, the charge is
\[
 (F+r+2)(4F+3r+6).
\]
[Graded.Numeric.scale](../../L37/port-source/work/OAI/NumberTheory/Transcendence/Tensor/Diagonal/SeparatorGraded.lean#L228) only asks about \(k\le2^{F_0}\). Its exact worst bill for this implementation at grade n is therefore \((F+F_0+2)(4F+3F_0+6)\), attained at \(k=2^{F_0}\). [Fuel.least](OrbFuel.lean#L38) takes the wider interval through \(2^F\), giving \(14F^2+26F+12\). The two agree at n=0. For \(n>0\) the new multiplier bill is already strictly smaller under the current growth law.

The larger cost remains in the **type of the budget**. [Budget.pow](../../L37/port-source/work/OAI/NumberTheory/Transcendence/Tensor/Diagonal/SeparatorGraded.lean#L20) forces \(F_{\rm next}\ge F^{32}\) and `big` forces \(F\ge4096\). [Arithmetic.step](OrbNumeric.lean#L26) weakens the estimate into that grade. The numerical proof cannot choose a smaller grade growth law for an unchanged Budget. In [cheap](../../L37/port-source/work/OAI/NumberTheory/Transcendence/Tensor/Diagonal/SeparatorMeso.lean#L25), the additional base conditions impose \(F_0\ge\max(R+3,Z+10,t+1)\). The first entry is decisive at the specified T because \(4M+1>2^{R+2}\). This leaves a floor \((R+3)^{32^{34}}\) for the grade-34 use of cheap, even with an optimized starting fuel. A law using the grade-specific bill above would dominate the actual comparison, addition, repeated test and access costs. In particular it dominates \(F(2F+2)\), \(F(F+1)\), \(4096F\) and \(3F+1\) at \(F\ge4096\). The generic [repeat_cost](../../L37/port-source/work/OAI/NumberTheory/Transcendence/Tensor/Diagonal/SeparatorGraded.lean#L87) permits arbitrary \(F^2\) repeated F times. That stronger auxiliary signature must be specialized for such a change. The finite scans have sizes 4, 1024 and 3074. The scalar crossover at 16 in [Fuel.cubic](OrbFuel.lean#L62) does not pay these scans.

I recomputed all 24 hashes in [step-Numeric/sealed.json](step-Numeric/sealed.json), plus all ten private outputs listed in the [OrbFuel](OrbFuel.receipt.json) and [OrbNumeric](OrbNumeric.receipt.json) receipts. All matched. [CheckNumeric](CheckNumeric.log) records identical interface and a different term, with the original SeparatorNumeric unavailable. [ReplayNumeric](ReplayNumeric.log) records 2,957 modules, 78,730 safe declarations and 29 already in upstream on [Lean 4.37.0](ReplayNumeric.receipt.json). This is a supported replay. The separate Lean engine live437 record of `FieldTarget.OrbMatrixInput.matrix_obstruction` at revision `6c6c7ba1b2ac4c67177182e89e60d77738c57b0b845447ba709240e37f4c7d35` is the older loaded context. The engine reported `orb-reinforce28-8d8c3eb838` as source previews.

Using the zero-based IDs and fifth-column edges of [the exporter](ReplayNumeric.lean#L15) in [the sealed graph](step-Numeric/graph.tsv.gz), the following arrows run from supplier to consumer. Each arrow displayed has one immediate consumer in this graph.

* `Separator.Fast.test 52455 → cheap 73068 → meso 37098 → HasMeso.assemblyStep 45073 → matrix_obstruction 58644`.
* `Graded.Numeric.assemblyStep 46976 → matrix_obstruction 58644`. See the [direct replacement table](removed/Numeric/direct.tsv).
* `Loom.row_fast 41926 → fastA 35191 → exists_soup 35031 → PhaseA.final 40598 → CompressionImpliesPhaseA.assemblyStep 63322 → matrix_obstruction 58644`.
* `Recut.assemblyStep 76099 → matrix_obstruction 58644 → OrbArithmetic.price_exists 58735`.

The [endpoint counts](step-Numeric/endpoints.tsv) show the substitution on ByOrbit, ByFirst, ByDigits and Sharp.FromChannel.chebotarev. The two-input Cylinders.orbit_paid path stays at 7,539 project rows. Dependency arrows describe proof terms. [OrbFoundation](../orb-arithmetic27/OrbFoundation.lean#L202) explicitly supplies the numeric instance to HasMeso.

## 2. Rebuilding the cost of the whole separator

The calculation keeps the order of the [original tests](../../L37/port-source/work/OAI/NumberTheory/Transcendence/Tensor/Diagonal/SeparatorFast.lean#L82), including the four summands and three left-associated additions of each add4, both nested trial quantifiers in Pick, and uniform budgets for each call of Test.all or Test.ex. It removes intermediate widening to named grades. This is the cost of a proposed rederivation from the same ungraded lemmas. A call of the opaque old `test` only exposes grade 34.

Track two numbers on each natural-valued result, an inclusive magnitude bound \(x\le 2^n\) and a per-digit fuel k. [NDigits](../../L37/port-source/work/OAI/NumberTheory/Transcendence/Tensor/Diagonal/DSLArithmetic.lean#L361) allows n and k to differ. With argument costs k,l the bounds are

| Call | Fuel |
|---|---:|
| add, eq | \((n+2)(k+l+2)\) |
| multiply by a known natural | \((n+2)(k+3(n+2))\) |
| lt, le | \((n+3)(k+l+3)\), and one more for le |
| [Test.and, or, imp](../../L37/port-source/work/OAI/NumberTheory/Transcendence/Tensor/Diagonal/DSLLogic.lean#L106) | \(k+l+1\) |
| Test.not, [Test.all or ex](../../L37/port-source/work/OAI/NumberTheory/Transcendence/Tensor/Diagonal/DSLLogic.lean#L142) over b items | \(k+1\), \(b(k+1)\) respectively |
| [Codec.Easy.eq](../../L37/port-source/work/OAI/NumberTheory/Transcendence/Tensor/Diagonal/DSLLogic.lean#L395) on a codec of length h | \(h(k+l+2)\) |
| [ite](../../L37/port-source/work/OAI/NumberTheory/Transcendence/Tensor/Diagonal/DSLLogic.lean#L294) with condition cost c | \(c+k+l+1\) |

Use the output bound in add and mul, and a bound for both arguments in comparisons. Projection, raw source bits, constant words and fixed truth values cost zero. [Easy.prod](../../L37/port-source/work/OAI/NumberTheory/Transcendence/Tensor/Diagonal/DSLLogic.lean#L541) takes the common maximum for the two components. [Easy.fin_val](../../L37/port-source/work/OAI/NumberTheory/Transcendence/Tensor/Diagonal/DSLArithmetic.lean#L459) preserves the per-bit cost. The alphabet membership proof and local test have different sources. Only the latter starts with encoded environment coordinates already supplied.

### Recognition

The field lengths are \(R,R+1,R+3,2\) for name, volume, degree or total, and port respectively. The inclusive exponents for their **values** are \(R,R,R+2,2\). In particular the natural bound 4M fits \(2^{R+2}\) although the codec for Fin(4M+1) takes R+3 bits. The exact [alphabet](../../L37/port-source/work/OAI/NumberTheory/Transcendence/Tensor/Diagonal/SeparatorFast.lean#L43) length is
\[
 L=(10250t+1)R+24596t.
\]
A header has length \(1027R+4\), a sum row \(3R+8\) and a round \(10249R+24596\).

Substitute [fast_fin](../../L37/port-source/work/OAI/NumberTheory/Transcendence/Tensor/Diagonal/DSLArithmetic.lean#L493), [Fast.prod](../../L37/port-source/work/OAI/NumberTheory/Transcendence/Tensor/Diagonal/DSLLogic.lean#L545) and [Fast.pi](../../L37/port-source/work/OAI/NumberTheory/Transcendence/Tensor/Diagonal/DSLLogic.lean#L583) into [recognize](../../L37/port-source/work/OAI/NumberTheory/Transcendence/Tensor/Diagonal/SeparatorFast.lean#L67). The port uses `Numeric.fin 4` here, so the cost in this calculation is 15. Later, the Phase A env codec uses the separate port cost 3. The exact recognition bill A and free key are

```text
name = 3(R+3)                    vol = 3(R+4)                 total = 3(R+6)
row = name + 15 + 2 total + 3
head = name + vol + total + 1024(name+1) + 3
roundCodec = head + 3074(row+1) + 1
A = (t+1)(name+1) + t(roundCodec+1) + 1
  = (30750R+207030)t + 3R + 11
key = 0
```

[Codec.Fast](../../L37/port-source/work/OAI/NumberTheory/Transcendence/Tensor/Diagonal/DSL.lean#L91) also requires \(L\le A\). This holds term by term. In particular \(L>R\), so any common Fast budget for this codec costs at least B-index \(a+1\). The raw [environment length](../../L37/port-source/work/OAI/NumberTheory/Transcendence/Tensor/Diagonal/MesoSpec.lean#L60) \(5(R+L)+8\) does not need to fit as a separate input cost.

### Uniform call costs inside one round

The next recurrences are an integer ledger. Concatenation denotes multiplication. Every logical connective is charged, even for repeated predicates. The maxima for [counts and weight](../../L37/port-source/work/OAI/NumberTheory/Transcendence/Tensor/Diagonal/SeparatorFast.lean#L140) use the eligible branch. The other branches cost 0, \(3(R+3)\) or \(2R\). Raw volume is at most M, degree at most 4M, hence \(Qd+v\le 2^{R+Z+3}\).

```text
N = R+Z+3
load = (N+2)(3(R+Z+4)² + 2)
earlier = (N+3)(2 load+3) + (N+2)(2 load+2) + 3(R+3) + 2
counts = 4R + earlier + 2
flag = 2R + counts + 3
weight = 116 flag + 136
```

Each weight flag is 0 or 1. Three consecutive additions use exponents 1, 2, 2. Thus the first two costs are \(3(2\,flag+2)\) and \(4(3(2\,flag+2)+flag+2)\), giving the stated final weight. [Round.weight](../../L37/port-source/work/OAI/NumberTheory/Transcendence/Tensor/Diagonal/SeparatorRound.lean#L49) has bound 4 on arbitrary environments, including inconsistent certificates.

In [mask](../../L37/port-source/work/OAI/NumberTheory/Transcendence/Tensor/Diagonal/SeparatorFast.lean#L128) only the neighbour row and side need the selector. Self stays free. The [parent](../../L37/port-source/work/OAI/NumberTheory/Transcendence/Tensor/Diagonal/SeparatorFast.lean#L92) branch uses `depth+1≤M`, a raw port and a 16-unit port comparison. The [read and subtree](../../L37/port-source/work/OAI/NumberTheory/Transcendence/Tensor/Diagonal/SeparatorFast.lean#L111) branch retains four independently selected reads.

```text
root = 2R                         m = 2R+1
U = (R+2)(m+2)                    E = (R+2)(U+2)
all = 4((R+3)(U+3)+2)
atRoot = root + 2(R+2) + 4 + 2
chosen = 4(4+E+2)                 tie = 4(E+16+2)
parent = all + atRoot + root + 1 + chosen + tie + 4
read = U + 2(2m+2) + m + 3
S₂ = (R+5)(2 read+2)
S₃ = (R+6)(S₂+read+2)
S₄ = (R+6)(S₃+read+2)
rhs = (R+7)(weight+S₄+2)
subtree = (R+7)(rhs+2)
base = root + 2(R+4) + 1
agree = 4((R+3)(m+2)+1)
sums = 3074(parent+subtree+base+agree+4)
```

The 2, 3 and 4 read bounds are \(8M,12M,16M\). Inclusion of the weight raises the safe exponent to \(R+5\) because \(16M+4>16M\). A certificate being tested need not already satisfy the subtree equation. The uniform digit sum cannot use the target field's bound before testing equality. In particular S₄ starts with \(4R^5\), and the two outer numerical calls give \(4R^7\) per statistic.

For [Hit and Check](../../L37/port-source/work/OAI/NumberTheory/Transcendence/Tensor/Diagonal/SeparatorFast.lean#L172), \(k\in\{0,\ldots,1023\}\). The uniform worst-case product \(k d\) and \(1024\cdot below\) have exponent \(R+12\). The upper endpoint \(1024(below+mass)\) needs \(R+13\). The eligible total times \(1024Q\) needs \(R+Z+12\). The repeated checks follow [Pick](../../L37/port-source/work/OAI/NumberTheory/Transcendence/Tensor/Diagonal/SeparatorDecision.lean#L115), including the universally quantified least-trial condition in the existential branch.

```text
I = 3(R+14)²
J = (R+15)(2(R+5)+3(R+15))
interval = (R+15)(2I+3) + (R+16)(I+J+3) + 2
hit = 4(R+4) + 2R + interval + 4
quant = 1024(hit+1)
ok = (R+Z+15)(load + 3(R+Z+14)² + 3)
center = 1024(ok+2) + 2R + 1
first = 1024(ok + 2R + 1024(ok+2) + 3)
check = 4(R+4) + quant + center + first + 4
heads = 4(2R + 2(1027R+4) + 2)
roundTest = heads + sums + check + 2
P = roundTest + 2R + 2
D = 2R + 1 + t P
```

The last two lines count the [transition equality and initial equality](../../L37/port-source/work/OAI/NumberTheory/Transcendence/Tensor/Diagonal/SeparatorFast.lean#L228). The final separator test costs D. The three supplier obligations are \(A,0,D\) and the common allowance is their maximum.

**Arithmetic verification.** Expanding P over nonnegative integer coefficients, the homogeneous totals from degree 7 down to degree 0 are

```text
12296, 68955968, 1600075406, 14540764890,
66265113806, 161837868042, 205386205332, 111344131233
```

Only \(12296R^7\) occurs at degree 7, and \(P(1,1)=561043126973\). These values can be reproduced by substituting \(R=Z=x\) into the ledger and collecting powers. I also recalculated natural maxima and the primitive calls separately on 50 small integer pairs for this and the following schedule. Both versions agreed on all 100 checks. The polynomial argument applies at the true scale without constructing any gigantic integers. Since \(Z\le R\), the lower degrees together cost at most \(561043126973 R^6\). In particular

\[
 12296tR^7<D<12297tR^7.
\]

### A shorter arithmetic proof using only existing lemmas

The [NDigits.sum](../../L37/port-source/work/OAI/NumberTheory/Transcendence/Tensor/Diagonal/DSLArithmetic.lean#L379) cost for b summands at fuel k with total at most \(2^n\) is \(b(n+2)(k+2)\). Use it for the four flags with total at most 4. Split the subtree equality over \(j:\mathrm{Fin}\,5\) by testing
\[
 (weight=j)\quad\land\quad
 (subtree=j+\textstyle\sum_i read_i).
\]
Existence is equivalent because [the system's weight bound](../../L37/port-source/work/OAI/NumberTheory/Transcendence/Tensor/Diagonal/SeparatorRound.lean#L60) holds for every environment. Each j is a fixed zero-cost constant within a branch. Sum **five** terms, j and the four reads, by NDigits.sum over `Option Port`. The explicit five-way disjunction avoids paying the expensive weight calculation inside the large-word equality. Replace just the weight and subtree entries by

```text
weight = 16(flag+2)
rhs = 5(R+7)(read+2)
subtree = 5(4(weight+2) + (R+7)(rhs+2) + 2)
```

Now \(P(1,1)=50558019745\). The top homogeneous part is
\[
 15109732R^4+59824128R^3 Z+89736192R^2 Z^2+
 59824128R Z^3+14956032 Z^4.
\]
Lower degree totals in descending order are \(2481796346,9795033776,19212257226,18829482185\). Every other term after removing \(15109732R^4\) is bounded by its coefficient times \((Z+1)R^3\). The scale inequalities imply \(R>10^{13}(Z+1)\), hence
\[
 15109732tR^4<D<15109733tR^4.
\]
This leaves the existing `load` cost, comparisons and Hit arithmetic intact. It uses no new gate construction. In either schedule the coefficient times t is smaller than \(2^T=B(1)\) by \(T^{\mathrm{far}}<2^T\). This proves the two B-index claims, since \(R^j=B(ja)\).

## 3. Taking the numerical result through Phase A

A suitable strengthened supplier gives, **for each Scale s**, a single [MesoScheme P](../../L37/port-source/work/OAI/NumberTheory/Transcendence/Tensor/Diagonal/MesoSpec.lean#L82) and three additional proofs on its very own codec, key and test with fuel \(A,0,D\) at width \(B(1000)\). Construct it from [scheme](../../L37/port-source/work/OAI/NumberTheory/Transcendence/Tensor/Diagonal/SeparatorConstruction.lean#L69) with exactly [the same shrink, depth and size checks](../../L37/port-source/work/OAI/NumberTheory/Transcendence/Tensor/Diagonal/SeparatorMeso.lean#L66). Widen once to fill the original fields. The extra proofs must be retained as a conjunction with this P. A numerical claim on an unrelated codec would not supply [CutParams](../../L37/port-source/work/OAI/NumberTheory/Transcendence/Tensor/Diagonal/PhaseALoom.lean#L106).

In [PhaseASpeed](../../L37/port-source/work/OAI/NumberTheory/Transcendence/Tensor/Diagonal/PhaseASpeed.lean#L36), keep the original loom allowance R. It covers the incoming row, label, charge and exponent data and ensures \(2^{row.len}\le M\) for the name embedding. The [row recognition](../../L37/port-source/work/OAI/NumberTheory/Transcendence/Tensor/Diagonal/PhaseASpeed.lean#L53) and [remaining FastData fields](../../L37/port-source/work/OAI/NumberTheory/Transcendence/Tensor/Diagonal/PhaseASpeed.lean#L90) can be charged before widening.

| Field | Fuel or exponent bound |
|---|---:|
| Row codec and good predicate together | \(6R+5A+D+31\) |
| Key codec | \(3(R+3)\) |
| Coordinate codec | \(30R+18A+119\) |
| Key and threshold projections | 0 |
| Weight, exponent digits and exponent magnitude exponent | R |
| Internal charge emissions | \(3R+10\) |
| Exterior charge emissions | \(2R+2\) |

For the row, the [environment](../../L37/port-source/work/OAI/NumberTheory/Transcendence/Tensor/Diagonal/MesoSpec.lean#L56) costs \(5(R+A+1)+24\). Both tests compose with zero-cost projections. Their conjunction costs \(R+D+1\), and [subtyping](../../L37/port-source/work/OAI/NumberTheory/Transcendence/Tensor/Diagonal/DSLLogic.lean#L514) adds one. A dart costs \(R+A+5\), including the separate three-unit port recognizer. A pair of darts costs \(2R+2A+11\). The two [tagged sums](../../L37/port-source/work/OAI/NumberTheory/Transcendence/Tensor/Diagonal/DSLLogic.lean#L701) with tiny and receipt allowances R give the coordinate entry. The emission total is the ticket \(2(R+1)\), the dense allowance R and [eight socket postings](../../L37/port-source/work/OAI/NumberTheory/Transcendence/Tensor/Diagonal/SocketCharge.lean#L65), using [sumElim](../../L37/port-source/work/OAI/NumberTheory/Transcendence/Tensor/Diagonal/SoupFast.lean#L361).

Let K be the maximum of these entries. It lies below \(12298tR^7\) or \(15109734tR^4\) respectively, so the same B index covers the whole [Soup.FastData](../../L37/port-source/work/OAI/NumberTheory/Transcendence/Tensor/Diagonal/SoupFast.lean#L82). The original `HasMeso` only supplies the weakened budget \(B(10^{100})\). The original `Loom.exists_soup` only exports `FastA` at \(B(10^{200})\). Update the supplier to [exists_soup](../../L37/port-source/work/OAI/NumberTheory/Transcendence/Tensor/Diagonal/PhaseASpeed.lean#L138) and carry the tighter evidence through [PhaseA.final](../../L37/port-source/work/OAI/NumberTheory/Transcendence/Tensor/Diagonal/PhaseA.lean#L125). A useful target is
\[
 \exists T_0\ \forall s,\ T_0\le s.T\to
 \forall F:\mathrm{Host}\,s,\ F.Fast\to
 \exists A_s:\mathrm{Soup}\,s,\quad
 A_s.SmallA\land A_s.Fast(B(1000),K(s))\land
 \forall x,\ Near(1/4,F.val(x),A_s.val(x)).
\]
The scale-dependent K is fixed independently of the host. The hypothesis for this Phase A target is the same `HasCompression` together with `SparseGenus` and the strengthened mesoscopic supplier. [FastData.mono](../../L37/port-source/work/OAI/NumberTheory/Transcendence/Tensor/Diagonal/SoupFast.lean#L497) restores the old interface on the *same soup* for the original second cut.

## 4. An actual smaller second-cut cap

There are three levels of improvement here. The first can be stated even with the old arithmetic and all current Phase B input types. Only the next two change what is charged to each packet. All proposals below still need Lean proofs.

**General volume calculation.** Let \(P_0\) be the maximum packet count in one job, \(\delta=\lceil\log_2 P_0\rceil\), W a uniform bit length for one key and one packet together, and \(v=3N B(peak-gap)\) the unchanged [profile quota](../../L37/port-source/work/OAI/NumberTheory/Transcendence/Tensor/Diagonal/PhaseBProfile.lean#L140). For each admitted profile the number of terminals is at most \(vW\) if the serialized tape is W. [Capsule.profile_bound](../../L37/port-source/work/OAI/NumberTheory/Transcendence/Tensor/Diagonal/Jobs.lean#L327) gives at most
\[
 (\#Key\cdot P_0\cdot\#Packet+1)^v\le 2^{v(W+\delta+1)}
\]
profiles. The length-index factor \(P_0\) is essential. Merely counting the serialized key and packet misses it. One can use any \(z=peak-gap+p+1\) for which \(3(W+\delta+1)\le B(p+1)\). Then both [sum_terminals](../../L37/port-source/work/OAI/NumberTheory/Transcendence/Tensor/Diagonal/PhaseBProfile.lean#L456) and [profile_card](../../L37/port-source/work/OAI/NumberTheory/Transcendence/Tensor/Diagonal/PhaseBProfile.lean#L503) fit \(N B(z)\).

[HasCompression](../../L37/port-source/work/OAI/NumberTheory/Transcendence/Tensor/Diagonal/GrammarSpec.lean#L113) quantifies over **every** p, z and t with \(100\le t\). Apply it afresh at slab index \(10^{1400}\), this z and width index 10000 as in [obtain_stage](../../L37/port-source/work/OAI/NumberTheory/Transcendence/Tensor/Diagonal/PhaseBSlabs.lean#L238). The threshold may change with z. [Grammar.Compression](../../L37/port-source/work/OAI/NumberTheory/Transcendence/Tensor/Diagonal/GrammarSpec.lean#L79) gives per-profile error `err(N B(z) B(1))` and that same accepted row bound. The [existing Near argument](../../L37/port-source/work/OAI/NumberTheory/Transcendence/Tensor/Diagonal/PhaseBSlabs.lean#L260) still has enough budget since profiles cost at most \(2^{N B(z)}\). The [output cap](../../L37/port-source/work/OAI/NumberTheory/Transcendence/Tensor/Diagonal/PhaseBOutput.lean#L127) is consequently \(N B(z+1)\), strictly inside the [SmallB allowance](../../L37/port-source/work/OAI/NumberTheory/Transcendence/Tensor/Diagonal/Soup.lean#L139) in each case below.

1. **Use the current tape.** Take \(W=B(10^{230})\), \(P_0=B(10^{960})\) and \(p=10^{230}\). [pair_fast](../../L37/port-source/work/OAI/NumberTheory/Transcendence/Tensor/Diagonal/PhaseBProfile.lean#L468) bounds the pair length on the original data. The coefficient inequality follows from \(\delta=10^{960}T\ll W\) and \(B(1)>9\). Thus a tighter recut index alone gives output cap \(N B(peak-gap+10^{230}+2)\) on the existing arbitrary Starter domain, compared with \(N B(peak-gap/2+1)\). No strengthened Numeric result is needed for this part.
2. **Keep a generic tighter FastData budget K.** Suppose \(K\le c_*tB(p)\) with \(p=7a\) or \(4a\) and the corresponding constant above. Keep \(P_0=B(10^{960})\). For \(n\le B(10^{950})\), the [generic support and magnitude theorems](../../L37/port-source/work/OAI/NumberTheory/Transcendence/Tensor/Diagonal/SoupFast.lean#L510) give public support at most \(nK+3\le P_0\) and magnitude at most \(nK2^K\). The public count coordinate is positive for nonempty input. Since \(K\le B(p+1)\), use signed magnitude exponent \(u=K+(10^{950}+p+1)T\). The [signed codec](../../L37/port-source/work/OAI/NumberTheory/Transcendence/Tensor/Diagonal/DSLArithmetic.lean#L278) needs u+2 bits and the [public tagged sum](../../L37/port-source/work/OAI/NumberTheory/Transcendence/Tensor/Diagonal/PhaseBProfile.lean#L278) adds four to the coordinate length. Thus \(W=2K+u+6\) suffices for the pair **length**. The same coefficient inequality holds because \(c_*t\) is linear in T with fixed coefficients. This would yield cap \(N B(peak-gap+p+2)\) for that family of starters.
3. **Keep the concrete Phase A soup.** Let n be the number of rows in a nonempty group. Let \(D_L=\#L.D\le B(1)\). From the [actual charge](../../L37/port-source/work/OAI/NumberTheory/Transcendence/Tensor/Diagonal/PhaseALoom.lean#L135), the ticket touches at most two coordinates, and each of four [socket pulses](../../L37/port-source/work/OAI/NumberTheory/Transcendence/Tensor/Diagonal/SocketCharge.lean#L21) touches at most two. The internal coordinates are shared across the whole group, so their support costs at most \(D_L\) **once**. [load_sum_elim, load_multiset_sum_le](../../L37/port-source/work/OAI/NumberTheory/Transcendence/Tensor/Diagonal/SoupFast.lean#L471) and [publicSum_eq](../../L37/port-source/work/OAI/NumberTheory/Transcendence/Tensor/Diagonal/PhaseBProfile.lean#L190) give
   \[
    0<load(publicSum)\le 10n+D_L+3,\qquad
    |publicSum(c)|\le n\,2^R\quad\text{for every coordinate }c .
   \]
   The three additional coordinates are row count, exponent and its negative. For the magnitude bound, the summands lie in disjoint tagged components. A ticket is at most 1 at any coordinate, four pulses at most 4 in total there, each internal charge and exponent at most \(2^R\) by the incoming loom hypothesis. No generic multiplier K is needed. Use \(P_0=B(10^{950}+1)\), \(u=R+10^{950}T\). The actual key length is R. If r is the old loom row length and \(g=\lceil\log_2 D_L\rceil\), the coordinate length is \(s.L+g+2r+2L+10\). This counts both option tags at each of the two [sum codecs](../../L37/port-source/work/OAI/NumberTheory/Transcendence/Tensor/Diagonal/DSLLogic.lean#L662), the receipt of length \(s.L+2\), and two darts. So the exact pair length and a uniform ceiling are
   \[
    W_{\rm pair}=R+u+s.L+g+2r+2L+16
       \le 3R+u+s.L+T+2L+16.
   \]
   Here \(r\le R,\ g\le T,\ s.L=B(10^6)\). Use the right side for W, which is positive and independent of the chosen host, with \(p=a\). The resulting cap is \(N B(peak-gap+a+2)\). This route bypasses the larger test charge **for packet sizing only**. The local test still has to meet its own Phase A bound.

### What needs to be replaced

* For the strengthened Meso witness, replace the proof of [Separator.Fast.cheap](../../L37/port-source/work/OAI/NumberTheory/Transcendence/Tensor/Diagonal/SeparatorMeso.lean#L25) and how `meso` packages its result. Simply swapping another proof into `Numeric.assemblyStep : Numeric` leaves the current interface and all its grade floors. To remove the explicit dependency on Numeric at the client, supply the new witness directly in [matrix_obstruction](../orb-arithmetic27/OrbFoundation.lean#L190). Leaving the explicit instance argument in that application retains the graph edge.
* The old [FastA](../../L37/port-source/work/OAI/NumberTheory/Transcendence/Tensor/Diagonal/SoupFast.lean#L99) loses the smaller K. Use a new `Loom.exists_soup` and Phase A theorem retaining `FastData` at K. For case 3 also preserve the concrete codecs and the support and magnitude bounds on that very witness. A newly chosen existential codec may have different length even for the same soup.
* In case 1, keep all existing packets and their proofs, and re-establish the two volume estimates and second-cut compression at the smaller z. In cases 2 and 3, instantiate [public_bounds](../../L37/port-source/work/OAI/NumberTheory/Transcendence/Tensor/Diagonal/PhaseBProfile.lean#L228) and its [localize consumer](../../L37/port-source/work/OAI/NumberTheory/Transcendence/Tensor/Diagonal/PhaseBProfile.lean#L354) with the new amount exponent and packet index. This changes the dependent Signed, Job, Index and tape types. The existing [word and bits_inj](../../L37/port-source/work/OAI/NumberTheory/Transcendence/Tensor/Diagonal/PhaseBProfile.lean#L472) use only the pair's length proof. Pass that proof directly when W is the exact length. A small length by itself does not establish the stronger `pair_fast` proposition. Retain suitably widened recognizer costs for the separate [slab proofs](../../L37/port-source/work/OAI/NumberTheory/Transcendence/Tensor/Diagonal/PhaseBSlabs.lean#L46) and [output codec proofs](../../L37/port-source/work/OAI/NumberTheory/Transcendence/Tensor/Diagonal/PhaseBOutput.lean#L334). Every new amount exponent is positive, needed by [posting](../../L37/port-source/work/OAI/NumberTheory/Transcendence/Tensor/Diagonal/PhaseBSlabs.lean#L140). Keep the length index n−1 for n positive packets and the count coordinate that proves positivity. A new W also needs the [anchor](../../L37/port-source/work/OAI/NumberTheory/Transcendence/Tensor/Diagonal/PhaseBRows.lean#L37) and [terminal](../../L37/port-source/work/OAI/NumberTheory/Transcendence/Tensor/Diagonal/PhaseBProfile.lean#L443) positivity proofs. The new W and signed exponent are respectively below the old \(B(10^{230})\) and \(B(10^{220})\), so the old scalar upper bounds can be reused once their arguments are adjusted.
* A specialized second cut takes the strengthened starter evidence from the same Phase A output. [Recut.assemblyStep](../../L37/port-source/work/OAI/NumberTheory/Transcendence/Tensor/Diagonal/PhaseBOutput.lean#L535) currently quantifies over **all** soups with SmallA and FastA. The concrete bound in case 3 is not justified on that entire domain. Pair the two strengthened suppliers in the proof of matrix_obstruction, choose the scale above the maximum of their respective thresholds, and retain the very same host, first soup and final input. The [old client](../orb-arithmetic27/OrbFoundation.lean#L203) then needs only the ordinary SmallB and FastB consequences. A smaller cap is a quantitative internal result. The obstruction and the [price_pair endpoint](../orb-arithmetic27/OrbInput.lean#L27) still expose no fuel and yield no automatic reduction of Prime Orb q, width, seed height or sufficient slots.
