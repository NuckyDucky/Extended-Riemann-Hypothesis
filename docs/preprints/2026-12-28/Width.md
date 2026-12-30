# The four-site width budget

[Sharp estimate](../../../verification/liu-cylinder/research/prime-orb/width/PrimeOrbWidthBudget29.lean#L48) · [Price pair](../../../verification/liu-cylinder/research/prime-orb/width/PrimeOrbWidthBudget29.lean#L473) · [Lean audit](../../../verification/liu-cylinder/research/prime-orb/width/WidthAudit.lean) · [Six paths](EnginePriority.json) · [Recheck](CheckWidth.py)

**The projection can be removed. The bound is sharp for the unrestricted table estimate.** I rebuilt the compatible price pair without the earlier projection or any of the other 18 declarations connecting it to the old direct pair. The new proof still uses the inequality stored in the crossing term. An equality example explains exactly why it is needed in one part of the argument.

## An exact test with all entries equal to one

Fix natural numbers $u,v,w$, including zero. Let $I$ and $J$ have $2^u$ and $2^v$ elements. Take arbitrary integer tables $A,B,C,D$ on $I\times J$, each entry of absolute value at most one. At a fixed external input write

$$
S=\sum_{i,j\in I}\sum_{a,b\in J} A(i,b)B(i,a)C(j,a)D(j,b).
$$

There are $2^{2(u+v)}$ products, each of absolute value at most one. If all four tables are constantly one, all of the products add with the same sign. This proves the exact criterion

$$
\bigl(\forall A,B,C,D\text{ as above},\quad |S|\le 2^{2w}\bigr)
\quad\Longleftrightarrow\quad u+v\le w.
$$

[The Lean theorem](../../../verification/liu-cylinder/research/prime-orb/width/PrimeOrbWidthBudget29.lean#L48) quantifies over the four tables directly. It does not assume a legal `Term w`. Requiring legality at the outset would give the inequality for free. The all-ones choice proves the forward implication. For the reverse implication the upper bound uses only the number and size of the summands.

For example, take $w=5$. The promised bound is 1,024. At $u=2,v=3$ the all-ones example attains 1,024. At $u=2,v=4$ it attains 4,096. Each excess bit multiplies the largest possible value by four. That second example belongs to the unrestricted question. It cannot be packaged as a legal term of width five. For a given list with cancellations the estimate can still hold at larger widths. This calculation gives no universal lower bound on the cost of every price construction.

## Why a single missing name mattered

In the earlier proof, [an integer test with fixed rates](../../../verification/liu-cylinder/research/prime-orb/comparison/OrbDirectPair.lean#L82) rules out a purchase by applying an integer witness to rational columns. It avoids the projection `Crossing.Term.width`. The [construction of that test](../../../verification/liu-cylinder/research/prime-orb/comparison/OrbDirectPair.lean#L97) reaches the same field along six paths. All six begin with

```text
Direct.pair → Direct.failure → Direct.separation → Dense.intervals
→ Dense.fixed → Descent.failed_patch → Descent.straighten → Descent.descend
```

The paths then split. The final arrow from each row points to the old projection. The sum of the path counts is six.

| Paths | Branch after descent | How the width enters |
|---:|---|---|
| 3 | `RootedPrice.local_rule` reaches `AxisTables.scale` directly, through `scale_contract`, and through `small`. | The record update changes a face and a coefficient. Constructing the updated term carries its width certificate forward. |
| 1 | `CylinderTest.fit → read_bound → AxisTables.column_bound` | The number of summands gives $2^{2(u+v)}$. The width budget pays for the uniform $2^{2w}$ estimate required in the residue step. |
| 1 | `Spot.approx → Spot.child → Spot.aux_card` | The number of auxiliary states has to fit the patch budget. |
| 1 | `Spot.approx → Spot.child` | The proof also uses the inequality to bound load and to pay for the energy decrease. |

The [original matrix export](EnginePriority.json) identifies 19 names and 23 edges. Twelve edges are marked as value references and 11 as unknown. The [joined graph](Replay.md) has exactly the same directed edges on these names. It identifies two type references, from `scale_contract` and `small` to `scale`. The other 21 references occur outside the type. In particular, all four final edges are in values or proofs. Of the 15 nonempty subsets of those four edges, only the complete set disconnects the projection. This last statement concerns cuts restricted to the **four final edges**. An earlier common edge could disconnect all six paths.

The [audit of all 530 targets](TargetUse.md) finds three other direct users outside this pair. Two of them preserve legality when taking binary digits or restricting a table to a tile. Both are used in the matching theorem.

## The replacement

1. [`column_actual`](../../../verification/liu-cylinder/research/prime-orb/width/PrimeOrbWidthBudget29.lean#L67) first keeps the exact inner widths. The later comparison with $2^{2w}$ uses the inequality explicitly.
2. [`capacity`](../../../verification/liu-cylinder/research/prime-orb/width/PrimeOrbWidthBudget29.lean#L75) opens the original [constructor](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Tensor/Diagonal/PatchCrossing.lean#L40) and extracts its third field. The [new scaling function](../../../verification/liu-cylinder/research/prime-orb/width/PrimeOrbWidthBudget29.lean#L83) passes this proof explicitly.
3. [`Spot.aux_count`](../../../verification/liu-cylinder/research/prime-orb/width/PrimeOrbWidthBudget29.lean#L182) counts exactly $2^{4(u+v)}$ auxiliary states **before** link constraints are imposed. At this point the local term has width $k$, which can be smaller than the outer polygon width $w$. The child construction uses $u+v\le k$ to obtain $2^{4k}$, bound load and prove a decrease of at least $k$ in energy. This count does not give the number of legal linked states.
4. [The new descent](../../../verification/liu-cylinder/research/prime-orb/width/PrimeOrbWidthBudget29.lean#L276) returns through [separation and failure](../../../verification/liu-cylinder/research/prime-orb/width/PrimeOrbWidthBudget29.lean#L461) to the exact same price-pair type. I introduced no extra hypothesis in the price theorem. The earlier simultaneous residue argument remains in [`fit_by_budget`](../../../verification/liu-cylinder/research/prime-orb/width/PrimeOrbWidthBudget29.lean#L151).

The necessity theorem and the price proof answer different questions. The price proof uses the column upper bound. The converse in `binary_capacity_iff` explains the cost of requiring uniformity over **all** signed tables. In the joined graph the only Tensor-owned declaration reached by the table equivalence itself is `Crossing.Label`. No converse from prices to a width obstruction is asserted.

## What has been checked

**Local source and full walk.** The [single-file record](WidthLocal.json) is from Lean 4.37.0 using the pinned `DirectProbe` imports. The combined source includes the exact application at the earlier price-pair type. The transitive walk from `PrimeOrb.Direct.pair_by_budget` checked 93,608 names including the root, found no missing declaration and confirmed five required dependencies. It excluded the entire 19-name set, the earlier eight pricing and purchase suppliers and `sorryAx`. The price pair and the unrestricted capacity equivalence use only `propext`, `Classical.choice` and `Quot.sound`.

The top-level file used for the first split attempt shared its module name with an earlier input. I discarded that import test and used a single file with a distinct name for the local check. The public proof imports `OrbDirectPair`. The [standalone audit](../../../verification/liu-cylinder/research/prime-orb/width/WidthAudit.lean) imports that public width proof. [WidthCase.py](../../../verification/liu-cylinder/research/prime-orb/WidthCase.py) checks that reversing this split and import change reproduces the digest of the exact local source.

## The joined comparison

[Actions run 52384237940](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/actions/runs/52384237940) · [Joined job](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/actions/runs/52384237940/job/162036153870) · [Receipt and exact changes](WidthReplay.json) · [51 additional graph rows](WidthDelta.tsv)

All six jobs passed. The [baseline job](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/actions/runs/52384237940/job/162036153891) reproduced all 13 archived logs after normalizing line endings. The joined job checked the 488 earlier targets and seven width targets with the eight replacements installed. Its kernel report covers 3,079 modules and 80,646 eligible declarations, including 29 already present upstream. The union for the 495 targets contains 43,919 project names. The library walk reached 136,898 names with zero missing and zero rejected. The separate full walk of the hosted price pair checked 93,270 declarations including its root, confirming the same 28 exclusions and five required names as the local proof. Different imports explain why the two full counts should be kept separate.

| Same joined environment | Project declarations | Tensor declarations | Tensor modules |
|---|---:|---:|---:|
| `PrimeOrb.Direct.pair` | 8,549 | 5,138 | 93 |
| `PrimeOrb.Direct.pair_by_budget` | 8,554 | 5,129 | 93 |

The new proof drops 43 project names and adds 48. Of the 43 departures, 19 are precisely the names on the old width paths. The Tensor comparison is smaller. It loses **11** names and adds **two**.

- The old width projection disappears because [the new proof](../../../verification/liu-cylinder/research/prime-orb/width/PrimeOrbWidthBudget29.lean#L75) unpacks the term.
- `Spot.approx`, `Spot.aux_card` and `Spot.child` disappear along with seven generated helpers. The replacement passes the budget into the child explicitly and counts the auxiliary choices before applying the inequality.
- The new Tensor names, `Crossing.Term.casesOn` and `Crossing.Term.rec`, implement the case split. Both lead back to the record whose third field already carries $u+v\le k$.

Thus $5{,}138-11+2=5{,}129$. The first four price proofs in the [112 exit interviews](Exit.md) retained all 822 Tensor names of the earlier local product. This next revision keeps **821**. The one that disappears is `Term.width` itself. It belonged to both original supplier sets. The earlier matrix obstruction reaches it through `AxisTables.scale`. The old local product reaches it through `AxisTables.column_bound`. The overlap drops from 32 to 31, and the count is

$$
4{,}337+821-31+2=5{,}129.
$$

[The recorded paths](WidthReplay.json) also give the two new names in order, `capacity → Term.casesOn → Term.rec`. The proof continues to require the inequality. The [energy argument](Energy.md) makes a mathematical improvement using that same inequality. Download the [interactive map](WidthMap.html) and open it locally to trace the six paths or change a width.

Run `python3 -I -B CheckWidth.py` in this directory to check the project graph, the earlier matrix and the width records. To compare the hosted files as well, use the original ZIPs named in [the receipt](WidthReplay.json).

```sh
python3 -I -B CheckWidth.py --archive orb-extras-1.zip --baseline-archive orb-check-1.zip
```

The checker reads the archives in place and checks the file digests. It leaves the Lean kernel work to the [replay procedure](../../../verification/liu-cylinder/research/prime-orb/README.md).
