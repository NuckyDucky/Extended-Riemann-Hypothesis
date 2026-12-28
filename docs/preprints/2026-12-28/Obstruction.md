# Where the four-site obstruction enters

**I proved the compatible price-pair theorem through integer tests. My proof that those tests exist still uses the original tensor geometry.** The separation theorem, the modular obstruction and `NoCrossing` have the same mathematical content after the constants are quantified. Replacing the call to the earlier proof changed how I establish this condition.

[All 210 audits](AllChecks.json) · [Paths into the obstruction](Producer.json) · [Names by supplier](Producer.tsv) · [Check the comparisons](CheckObstruction.py)

**Scope of the counts below.** They belong to the loaded groups. The later [joined replay](Replay.md) checks all four price constructions under one counting rule. The same 112 Tensor declarations disappear from the matrix construction under both conventions. See [why each leaves](Exit.md) and [what the four-site width condition costs](Width.md). The [energy argument](Energy.md) strengthens the failed-patch step while preserving the theorem statement.

## 1. Three formulations of the obstruction

Put $N=2^w$ and $R_D(w)=2^{\lfloor w/D\rfloor}$ for positive integer width $w$ and $D>0$. A column is a contraction of four tables around the square with the two internal bit widths summing to at most $w$. A signed column has table entries in $\{-1,0,1\}$. It can itself have magnitude up to $N^2$. The target $X$ is the identity on the $N^2$ row and column labels. The code numbers the sites from zero. The paper numbers them from one.

| Statement | Quantifiers that matter |
|---|---|
| [Integer separation](../../../verification/liu-cylinder/research/prime-orb/comparison/CylinderRelation.lean) | Fix $C,D$ once. At arbitrarily large $w$, **for every** list of at most $R_D(w)$ signed columns there is an integer $f$ with $\lVert f\rVert_\infty\le N^C$ annihilating those columns and detecting $X$. The separator may depend on the list. |
| [Modular obstruction](../../../verification/cylinder-channels/comparison/axis/collision/radix/phase/rooted/RootedPrice.lean) | Fix $A,D$ once. At arbitrarily large $w$ no injective coding, signed list and integers $c_j$ with $\lvert c_j\rvert\le N^{2A+9}$ give a fit with coefficients $N^{-(A+9)}c_j$ modulo $N^A$ and entrywise error at most $N^{-A}$. The list bound is $R_D(w)$. |
| [NoCrossing](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Tensor/Diagonal/PatchCrossing.lean) | Deny the rule that for **every** $A,D$ one can choose a height constant $B$ and fit the target at **all sufficiently large** widths using $R_D(w)$ terms at most, integer tables of height $N^B$ and powers $2^{e_j}$ with $\lvert e_j\rvert\le Bw$. |

### Why the exponents move

* **From a failed fit to a test.** A counterexample to the test at height $2A+3$ would give a signed list invisible to every admissible separator. [Simultaneous approximation](../../../verification/cylinder-channels/comparison/axis/collision/radix/phase/AxisResidue.lean) would turn that list into a fit at precision $A$. The contrapositive appears in [CylinderTest.fit and tests](../../../verification/liu-cylinder/research/prime-orb/comparison/OrbSeparation.lean).
* **From a test to a failed fit.** There are $N^4$ entries. The crude bound on the sum of the absolute test weights is $N^{C+4}$. At modulus $N^{C+5}$ the pairing error is strictly less than one. At $N^{C+4}$ equality is possible in the estimate. It forces every test weight to have full magnitude, so the sum of the $N^2$ diagonal weights is even. A distance of one from a multiple of this even modulus would require an odd sum. [Parity.blocks_four](../../../verification/liu-cylinder/research/prime-orb/comparison/OrbParity.lean) closes this endpoint.
* **To the larger table rule.** [Signed binary expansion](../../../verification/liu-cylinder/research/prime-orb/comparison/OrbDigits.lean) costs at most $(Bw+1)^4$ columns per term. Ask the hypothetical rule for $A=C+4$ and $D+1$. It picks $B$ before the width. Eventually $R_{D+1}(w)(Bw+1)^4\le R_D(w)$. A sufficiently large successful test contradicts this fit. In the opposite direction [RootedPrice.local_rule](../../../verification/cylinder-channels/comparison/axis/collision/radix/phase/rooted/RootedPrice.lean) absorbs each scalar into one face, giving height constant $2A+9$. [Digits.equiv and fit_equiv](../../../verification/liu-cylinder/research/prime-orb/comparison/OrbEquivalence.lean) record both directions.

These implications leave the constants free to change. I do not identify individual width tests at unchanged height or list size.

## 2. The construction that supplies the tests

The direct price proof uses [Direct.separation](../../../verification/liu-cylinder/research/prime-orb/comparison/OrbDirectPair.lean), which selects a block from [Dense.intervals](../../../verification/liu-cylinder/research/prime-orb/comparison/OrbDense.lean). It does not apply the three-way equivalence to manufacture its hypothesis. Two subproofs meet at `Dense.fixed`.

### A slot must fail

In [Slots.windows](../../../verification/liu-cylinder/research/prime-orb/comparison/OrbMissing.lean) the separator scheme supplies the patch parameter $K$ before I choose $M=12000K+3$. This separator divides a diagram into smaller parts. The integer vector $f$ that detects the crossed target is a different object.

A slot has width range $[2^k,2^{k+n+1}]$. The next start is $n+13$ exponent steps later. Even the largest choice from one slot and the smallest from the next differ by a factor of at least $2^{12}$. Assuming every slot in both schedules contains a usable patch supplies the two compressions at **one scale**. The second acts on the output of the first.

By [Slots.pointwise](../../../verification/liu-cylinder/research/prime-orb/comparison/OrbSlots.lean) the compressed values $A(x)$ and $B(x)$ approximate $F(x)$ and $A(x)$ respectively, each within $1/4$ modulo $2$. The [host](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Tensor/Diagonal/HostSimulate.lean) supplies an input $x$ with $F(x)=1+B(x)$. For some integer $z$ this would give

$$
1\le |1-2z|\le 1/4+1/4=1/2.
$$

The conclusion is stronger than one missed call. Every width in at least one slot fails. The construction keeps the [two stages](../../../verification/liu-cylinder/research/prime-orb/comparison/OrbSlots.lean), [variable compression paths](../../../verification/liu-cylinder/research/prime-orb/comparison/OrbFlex.lean) and the [original near relation](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Tensor/Diagonal/Near.lean).

### A failed patch forces separation

For each sufficiently large missing width $W$, expansion fails at $2W$. Put $J=(4K)^2+1$. [Descent.failed_patch](../../../verification/liu-cylinder/research/prime-orb/comparison/OrbDescent.lean) produces a test at $\lfloor2W/J\rfloor$. Its contrapositive runs at that single quotient width. Without the test, a modular fit supplies a local crossing rule. Thin polygons terminate directly. At a crossing the proof lowers integer energy. Bounded descent, exact expansion and masking would give the missing expansion.

Why do no integer widths get skipped? For $J\ge2$, choose $W=\lfloor(tJ+1)/2\rfloor$. Then $tJ\le 2W\le tJ+1<(t+1)J$, so $\lfloor2W/J\rfloor=t$. For $J\le 2^{k+1}$ put $u=\lfloor 2^{k+1}/J\rfloor+1$. When $u\le t\le 2^n u$ we have $2^{k+1}<tJ\le 2^{k+n+2}$, so $2^k\le W\le 2^{k+n+1}$. These [endpoint bounds](../../../verification/liu-cylinder/research/prime-orb/comparison/OrbBands.lean) keep every selected $W$ inside the failed slot.

For fixed $n$ and integers $a>b>0$, there are common $C,D$ so every sufficiently large $Y$ admits $u\ge Y$ with $(2^n u)^b\le Y^a$ and tests for all integer $w\in[u,2^n u]$. In [the example with factor 100](../../../verification/liu-cylinder/research/prime-orb/comparison/OrbDense.lean) the upper constraint is $(100u)^{100}\le Y^{101}$. Covering **every** positive width uses a different bound. For fixed $b>0$ the bit height can be $O(w^{1+1/b})$, with the count rate fixed after $b$ is chosen. This does not supply one fixed linear height constant at every width.

## 3. What goes back into pricing

The [asymptotic span condition](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Schanuel/TensorPrice/Basic.lean) quantifies first over a height rate and a positive count rate, then chooses a finite alphabet of legal packets, then requires dual tests eventually. At rates $C+1$ and $1/(2D)$ a purchase supplies at most $2^{w/(2D)}$ terms. For $w\ge2D$ this fits the list bound. A short rational test that kills every listed column would have to kill the target.

The [table conversion](../../../verification/cylinder-channels/comparison/axis/collision/radix/square/AxisTables.lean) and [Direct.ticket](../../../verification/liu-cylinder/research/prime-orb/comparison/OrbDirectPair.lean) swap the two middle coordinates, view $f$ over $\mathbb Q$ and contradict that ticket. The single purchase is therefore impossible. The full order would imply that purchase with the identity map, one copy and the trivial spectator. Failure of full order is [equivalent](../../../verification/liu-cylinder/research/prime-orb/comparison/OrbFour.lean) to a non-tree price on tensors over $\mathbb Q$ at four sites and also to the square price normalization. The square normalization is an alternative certificate. The direct proof uses the non-tree witness.

[Four.universal](../../../verification/liu-cylinder/research/prime-orb/comparison/OrbFourSupply.lean) fixes one global price $H$ before the number field, digit data and embedding. The residue price $J$ may depend on all three. The proof reuses the field extension, local-to-global step and [OrbArithmetic.reduction](../../../verification/liu-cylinder/research/prime-orb/orb-arithmetic27/OrbInput.lean). The result supplies the original existential interface.

**Direction check.** The argument turns separation into failure of a purchase. It gives no extraction of separators for every signed list from a compatible price pair or from full-order failure. A finite alphabet of legal packets has constraints that the unrestricted signed list has forgotten.

## 4. Where the dependencies remain

I used the pinned `DirectProbe` graph for the following comparisons, with type edges and all imports included. A Tensor name is attributed by its **defining module**. The broader column counts every name in a module starting with `OAI.`. It includes the Tensor column.

| Proof or input | Tensor names | Tensor modules | All OAI names |
|---|---:|---:|---:|
| Original matrix obstruction | 4,474 | 75 | 4,644 |
| Scheduled proof of the same obstruction | 4,424 | 74 | 4,594 |
| Integer proof of the same obstruction | 4,403 | 74 | 4,573 |
| Direct construction of separation | 4,362 | 74 | 4,532 |
| Missing patch interval | 3,864 | 64 | 4,024 |
| From a failed patch to tests | 599 | 15 | 609 |
| Single purchase excluded given separation | 106 | 7 | 259 |
| Direct price pair with all inputs produced | 5,153 | 94 | 7,925 |

The first three rows all prove [RootedPrice.Obstruction](../../../verification/cylinder-channels/comparison/axis/collision/radix/phase/rooted/RootedPrice.lean). The direct construction has the integer conclusion. Its entire 4,362-name Tensor set is contained in the older matrix proof's set. There are 112 names only in the older set. This is a comparison between equivalent formulations. The [bridge from separation to the modular obstruction](../../../verification/liu-cylinder/research/prime-orb/comparison/OrbSeparation.lean) has 11 Tensor dependencies already present in the 4,362. This last comparison is a union of two recorded sets. It does not certify a new application.

**What still comes from the library.** The two production branches share 101 names. Their union gives all 4,362 Tensor names and all 4,532 OAI names. The extra 170 come from the shared batching module (160) and the tensor-price interface under Schanuel (10). The simultaneous residue theorem itself has no OAI-owned dependency in this graph.

The following eight assembly results are reached in the missing-patch branch. I counted each result and its Tensor dependencies. The third column asks how many occur only in that one set among the eight. Other paths through the proof can reach those same names.

| Assembly result | Tensor names | Unique among eight |
|---|---:|---:|
| Host | 985 | 718 |
| HasMeso | 670 | 136 |
| HasSeparator | 328 | 13 |
| HasPanelCert | 274 | 226 |
| Graded.Numeric | 203 | 19 |
| SparseGenus | 142 | 56 |
| HasNames | 108 | 24 |
| HasOpenLift | 80 | 6 |

The union comprises 1,880 names. This leaves 1,984 names in the missing-patch proof outside those eight sets. The diagram separator, panel bounds and host are substantial retained inputs. Replacing only the assembly calls would leave the lower-level proof to account for. In the direct imports the numeric result is attributed to the historical owner. The separate replacement replay installs `OrbNumeric` in its place.

### Two ways the fit enters

The two relevant paths share the prefix

```text
Direct.pair → Direct.failure → Direct.separation → Dense.intervals
→ Dense.fixed → Descent.failed_patch → Descent.straighten → Descent.descend
```

* `CylinderTest.fit` reaches both `RootedPrice.Fit` and `AxisResidue.dyadic`.
* `RootedPrice.local_rule` also reaches `RootedPrice.Fit`. The two are the only direct callers of the fit definition in this proof. Only the first calls the residue theorem.

`Direct.cannot_buy` reaches neither. This separates the task of constructing the tests from applying one to deny the purchase. [Kernel.choose](../../../verification/liu-cylinder/research/prime-orb/comparison/OrbChoose.lean) supplies a simultaneous selection from a finite nonempty set under short-mode positivity and a size bound. It reaches zero Tensor names. That conditional result sits outside the price derivation.

### Which proofs reach the historical statements?

The [full inventory](AllChecks.json) records 43 named probes for each of the 210 registered targets across 39 modules. All walks completed, with zero missing edges and no truncation. Only `propext`, `Classical.choice` and `Quot.sound` were admitted. The source hashes, loaded revision, groups and graph digests matched on both checks surrounding the walks.

* Exactly three targets reach [the historical matrix supplier](../../../verification/liu-cylinder/research/prime-orb/orb-arithmetic27/OrbFoundation.lean). They are `Four.supported_failure`, `Four.supported_square` and `Four.supported`.
* Seven reach the separate implication `RootedPrice.obstruction` from `NoCrossing`. Five belong to the scheduled route. The two others prove the equivalences `Digits.equiv` and `Digits.fit_equiv`. The forward proof `Digits.no_crossing` takes separation as input and avoids that implication.
* None of the 210 reaches the earlier `OrbArithmetic.price_pair` or `OrbArithmetic.price_exists`. The old interface is used to specify the expected type. The graph of the resulting theorem records the type after elaboration.
* The direct pair reaches neither of these old suppliers, neither old purchase lemma, nor the preassembled crossing, patch, phase and recut steps tested in the inventory. [The two original suppliers](../../../verification/liu-cylinder/research/prime-orb/orb-arithmetic27/OrbInput.lean) remain available through imports.

**Counting rule.** The [registered groups](../../../verification/liu-cylinder/research/prime-orb/CheckGroups.json) isolate each compiler check. For a common comparison I selected one graph containing all the price constructions. The helper `AddMonoidHom.mk.congr_simp` is attributed to a Tensor module in `DirectProbe` and absent from the corresponding Tensor set in `ReturnProbe`. Thus the integer pair has 5,194 here and 5,193 in its registration group. The sealed historical graph also stops at declarations already present in its base. Its 5,250 is a different reference count.

## 5. Reproducing the audit

Run these from the folder containing this note in the repository. Both commands read the published records only.

```sh
python3 -I -B CheckEvidence.py
python3 -I -B CheckObstruction.py
```

The first checks the seven observed workflow cases, twelve detailed audits and the price sets. The second checks the full target inventory against [Comparisons.tsv](../../../verification/liu-cylinder/research/prime-orb/Comparisons.tsv), the branches and the eight assembly sets. The [direct graph summaries](Producer.json) show selected shortest paths and all reached incoming edges at the fit step. The [columns](Producer.tsv) permit set comparison by declaration. Every path in the full inventory identifies whether its **first edge** is in the type or only in the proof. Later edges may traverse either.

These checks verify the consistency of the recorded evidence. Use the separate [kernel replay procedure](../../../verification/liu-cylinder/research/prime-orb/README.md) for the source proof. A count is evidence of reuse in a particular environment. The data do not identify an indispensable minimum.
