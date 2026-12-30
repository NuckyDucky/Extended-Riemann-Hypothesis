# What the width buys in the price proof

[Price theorem](../../../verification/liu-cylinder/research/prime-orb/width/PrimeOrbEnergy29.lean#L344) · [Load and energy](../../../verification/liu-cylinder/research/prime-orb/width/PrimeOrbPatchGap29.lean#L38) · [Six paths to the old field](Width.md) · [Interactive calculation](WidthMap.html) · [Full audit specification](../../../verification/liu-cylinder/research/prime-orb/width/EnergyAudit.lean)

The same price theorem now follows from a smaller induction budget. The proof uses the legal width condition twice in the polygon step. It keeps the load at each site from rising and pays for a drop of **at least twice the crossing width** in the integer energy. This second bound is sharp. The proof also starts from a smaller upper bound on energy.

There is a reason to keep the width condition under review. A single column with entries zero or one can give the target exactly, with every reading at most one in absolute value, if we remove the width limit. A rank calculation shows why this trick fails for legal columns. These facts separate three questions.

| Question | Checked answer |
|---|---|
| Is a small reading enough to enforce the width condition? | No. One column of total width $3k$ already defeats the unrestricted integer test. |
| Could a different **single** exact column be legal at $k>0$? | No. Each of its two inner widths must be at least $k$, even for arbitrary integer entries. |
| Can the full list condition be expressed using energy? | Yes. Requiring each column to avoid increasing energy on one specified polygon recovers precisely the same test, with the same list and height bounds. |

## A small reading can hide an exact crossing

Write $x,y,z,s$ for four $k$-bit labels. The target is $[x=z][y=s]$. An integer test seeks a function $f$ whose dot product vanishes on every offered column and is nonzero on the target. For fixed $C,D,k$ the list can have up to $2^{\lfloor k/D\rfloor}$ entries, with $|f|\le 2^{Ck}$. Lean uses natural division, including the convention $k/0=0$. The price argument chooses $D>0$.

In a [raw column](../../../verification/liu-cylinder/research/prime-orb/width/PrimeOrbRawWitness29.lean#L35) we give two internal widths $u,v$ and four integer tables. Indices $i,j$ have $u$ bits and $a,b$ have $v$ bits. The readout is

$$
\sum_{i,j,a,b} T_1(x,i,b)\,T_2(y,i,a)\,T_3(z,j,a)\,T_4(s,j,b).
$$

[Set $u=2k$, $v=k$](../../../verification/liu-cylinder/research/prime-orb/width/PrimeOrbRawWitness29.lean#L65) and encode two $k$-bit labels as one $2k$-bit label. Use four indicator tables.

| Table | Its value is one exactly when |
|---|---|
| $T_1$ | $i=\mathop{\mathrm{encode}}\nolimits(x,b)$ |
| $T_2$ | $i=\mathop{\mathrm{encode}}\nolimits(a,y)$ |
| $T_3$ | $j=0$ and $a=z$ |
| $T_4$ | $j=0$ and $b=s$ |

Only $j=0,a=z,b=s,i=\mathop{\mathrm{encode}}\nolimits(x,s)$ can contribute. The second table then asks if $(x,s)=(z,y)$. Hence the readout is the target at **every** input. Even with no height limit, any $f$ killing this column kills the target. The [one-column witness](../../../verification/liu-cylinder/research/prime-orb/width/PrimeOrbRawWitness29.lean#L122) fits the length bound at every width and the pointwise bound $2^{2k}$. Its total width is $3k$. At $k=0$ it is legal. At every $k>0$ it violates $u+v\le k$.

This is why a pointwise estimate for a selected family would still need to be joined to the geometry of **that same family**. The all-ones example in [the table estimate](Width.md) quantifies over all possible tables. It answers a different question.

### Two matrix factorizations

The [rank proof](../../../verification/liu-cylinder/research/prime-orb/width/PrimeOrbRawRank29.lean#L17) assumes only that one integer column equals the target at every input. Take adjacent pairs as row and column labels. Each arrangement below gives an identity matrix of size $2^{2k}$. Grouping the internal sums factors that matrix through the indicated intermediate labels.

| Rows | Columns | Intermediate labels | Consequence |
|---|---|---|---|
| $(x,y)$ | $(z,s)$ | $(a,b)$ | $2^{2k}\le 2^{2v}$ |
| $(x,s)$ | $(z,y)$ | $(i,j)$ | $2^{2k}\le 2^{2u}$ |

Thus [both $u$ and $v$ are at least $k$](../../../verification/liu-cylinder/research/prime-orb/width/PrimeOrbRawRank29.lean#L71). This shows $2k\le u+v$ for a single exact representation. The explicit example gives $3k$. This comparison leaves room between those bounds and does not settle sums of columns, approximate fits or the minimum separator height.

## What a polygon sees

Fix four distinct sites in cyclic order on an $N$-gon. At every touched site the old crossing contributes $k$ units of load. The two replacement pairs contribute $u+v$. Every other site is unchanged. With the same background load on both sides, [nonincrease at all sites](../../../verification/liu-cylinder/research/prime-orb/width/PrimeOrbPatchGap29.lean#L38) is equivalent to $u+v\le k$. A [fixed ceiling](../../../verification/liu-cylinder/research/prime-orb/width/PrimeOrbPatchGap29.lean#L52) permits additional width whenever all four touched sites have enough room. This distinction matters if the list is chosen for just one polygon.

Give a strand of span $t$ energy $t(N-t)$ per bit. For consecutive gaps $a,b,c,d>0$ summing to $N$, let $X$ be the sum for the diagonals $13,24$, $H$ the sum for sides $12,34$ and $V$ the sum for sides $23,14$. The [gap identities](../../../verification/liu-cylinder/research/prime-orb/width/PrimeOrbPatchGap29.lean#L80) give

$$
X-H=2bd,\qquad X-V=2ac,\qquad H+V-X=(a+c)(b+d).
$$

For a legal replacement, both $H$ and $V$ are at most $X-2$. Therefore

$$
uH+vV\le (u+v)(X-2)\le kX-2k.
$$

[Equality holds](../../../verification/liu-cylinder/research/prime-orb/width/PrimeOrbPatchGap29.lean#L180) on the square when $u+v=k$. In the other direction, any single exact column at $k>0$ costs at least $k(H+V)>kX$ by the two rank bounds. That is [strict growth at every placement](../../../verification/liu-cylinder/research/prime-orb/width/PrimeOrbPatchTransfer29.lean#L98).

### One placement detects every excess bit

On the square a small excess can still save energy. For a test that detects every excess, [choose gaps](../../../verification/liu-cylinder/research/prime-orb/width/PrimeOrbPatchGap29.lean#L138) $1,1,L,L$ with $L=2k+1$. Then $N=4k+4$, $H=V=L^2+4L+1$ and $X=H+2L$. If $u+v\ge k+1$ then

$$
uH+vV-kX \ge H-2kL=5L+1>0.
$$

At $k=6$ take $u=7$ and $v=0$. Only the placement changes.

| Gaps | $X$ | $H=V$ | Old $kX$ | New $uH+vV$ | Change |
|---|---:|---:|---:|---:|---:|
| $1,1,1,1$ | 8 | 6 | 48 | 42 | $-6$ |
| $1,1,13,13$ | 248 | 222 | 1,488 | 1,554 | $+66$ |

Download [the offline map](WidthMap.html), open it in a browser and select **Energy** to vary the widths. These numbers concern the integer used for induction. The price comparison in the paper uses a real-valued tensor price.

For any $C,D,k$, [the transfer](../../../verification/liu-cylinder/research/prime-orb/width/PrimeOrbPatchTransfer29.lean#L35) forgets the stored width proof and exponent. In the reverse direction it reconstructs the proof and sets the exponent to zero. The test only reads the four tables. It keeps the same signed entries, the same list length, and the same separator height. The legal integer test is equivalent to the raw test restricted **column by column** by any of the following conditions.

- [Load never increases](../../../verification/liu-cylinder/research/prime-orb/width/PrimeOrbPatchTransfer29.lean#L63) at the sites of a fixed arbitrary quadruple, with the same background load.
- [Energy never increases](../../../verification/liu-cylinder/research/prime-orb/width/PrimeOrbPatchTransfer29.lean#L68) at any placement on any polygon.
- [Energy never increases](../../../verification/liu-cylinder/research/prime-orb/width/PrimeOrbPatchTransfer29.lean#L85) at the designated placement with $4k+4$ sites.

The placement depends only on $k$. A single arbitrary placement can fail as the square demonstrates. The comparison says nothing about allowing a different list at every placement.

## How much induction this saves

The [child theorem](../../../verification/liu-cylinder/research/prime-orb/width/PrimeOrbPatchChild29.lean#L20) preserves the evaluation identity and size estimates while requiring a decrease of at least $2k$ in the parent's energy. A [separate child theorem](../../../verification/liu-cylinder/research/prime-orb/width/PrimeOrbPatchChild29.lean#L63) starts with a raw signed column passing the designated placement test.

At outer width $w$ each site carries at most $32w$ bits. [Summing incidences](../../../verification/liu-cylinder/research/prime-orb/width/PrimeOrbEnergy29.lean#L60) counts every strand twice, including a loop. Total strand width is at most $16Nw$. Each strand costs at most $\lfloor N^2/4\rfloor$ per bit. The [initial energy](../../../verification/liu-cylinder/research/prime-orb/width/PrimeOrbEnergy29.lean#L79) is therefore at most $Mw$ with

$$
M=16N\lfloor N^2/4\rfloor.
$$

Put $J=N^2+1$ and $k=\lfloor w/J\rfloor$. For fixed natural $M,J,\ell$ with $J>0$, the [strict comparison](../../../verification/liu-cylinder/research/prime-orb/width/PrimeOrbEnergy29.lean#L18) satisfies

$$
\left(Mw<2\ell\lfloor w/J\rfloor\text{ for all sufficiently large }w\right)
\quad\Longleftrightarrow\quad MJ<2\ell.
$$

Indeed, $J\lfloor w/J\rfloor\le w$ forces the forward direction. Conversely write $w=Jq+r$, $0\le r<J$. Once $q\ge MJ+1$, $Mr<q$. Then $Mw<(MJ+1)q\le 2\ell q$. The [least depth for this comparison](../../../verification/liu-cylinder/research/prime-orb/width/PrimeOrbEnergy29.lean#L45) is $\lfloor MJ/2\rfloor+1$.

| Induction budget | General formula | Four sites with $J=17$ |
|---|---|---:|
| Earlier choice using $M_0=32N^4$ | $2M_0J+1$ | 278,529 |
| Double the drop and sharpen the floor estimate, keeping $M_0$ | $\lfloor M_0J/2\rfloor+1$ | 69,633 |
| Also sum the site loads | $\lfloor MJ/2\rfloor+1$ | **2,177** |

Lean checks the [four-site arithmetic](../../../verification/liu-cylinder/research/prime-orb/width/PrimeOrbEnergy29.lean#L94) without axioms. The actual [price construction](../../../verification/liu-cylinder/research/prime-orb/width/PrimeOrbEnergy29.lean#L234) takes $N=4K$. The precision estimate in [the descent](../../../verification/liu-cylinder/research/prime-orb/width/PrimeOrbEnergy29.lean#L148) still uses the separate factor $2J$. These numbers bound induction levels in one proof. They give neither an elapsed-time estimate nor a lower bound on the depth of all possible proofs.

## Which of these facts enters the price?

The shorter route goes through [the new approximation step](../../../verification/liu-cylinder/research/prime-orb/width/PrimeOrbEnergy29.lean#L106), [straightening](../../../verification/liu-cylinder/research/prime-orb/width/PrimeOrbEnergy29.lean#L214), [separation](../../../verification/liu-cylinder/research/prime-orb/width/PrimeOrbEnergy29.lean#L332) and [the price pair](../../../verification/liu-cylinder/research/prime-orb/width/PrimeOrbEnergy29.lean#L344). The final [application](../../../verification/liu-cylinder/research/prime-orb/width/PrimeOrbEnergy29.lean#L360) checks the exact original type. The route uses the new load, gap, drop, ceiling and depth estimates. It still reads the legal budget through [`AxisTables.capacity`](../../../verification/liu-cylinder/research/prime-orb/width/PrimeOrbWidthBudget29.lean#L75), uses the simultaneous residue step and relies on the surrounding Tensor construction.

The [audit](../../../verification/liu-cylinder/research/prime-orb/width/EnergyAudit.lean) requires 18 declarations and excludes 46. The exclusions include the earlier eight suppliers, all 19 names on the old paths to `Term.width`, the previous budget pair, the earlier energy bound and drop, and `sorryAx`. The raw witness, rank theorem, designated-placement transfer and raw child are separate checks. The price proof does not use them.

The [local record](../../../verification/liu-cylinder/research/prime-orb/width/Energy.json) contains six checked proof files, 35 selected results and a separate full dependency audit. The local walk from `PrimeOrb.Direct.pair_by_energy` checked 93,629 declarations including the root, with none missing. Its axiom report lists only `propext`, `Classical.choice` and `Quot.sound`. [EnergyCase.py](../../../verification/liu-cylinder/research/prime-orb/EnergyCase.py) checks the exact sources, including the one public import substitution and a final line-ending normalization. The [priority record](EnginePriority.json) preserves the distinction between a matched compiler receipt and a ready catalogue graph.

## What changed in the public replay?

All six jobs passed in the [530-target run](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/actions/runs/52391466416) with all eight replacements installed. The [joined check](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/actions/runs/52391466416/job/162068551965) kept every row in the 495-target project graph, then added [174 rows](EnergyDelta.tsv). Its 35 new targets include the raw example and rank bound. Both reach zero Tensor declarations under the same counting rule.

| Quantity | Explicit width | Energy |
|---|---:|---:|
| Project declarations used by the price pair | 8,554 | 8,575 |
| Tensor declarations among them | 5,129 | **5,115** |
| Tensor modules | 93 | 93 |

The two estimates below account for all 14 Tensor departures at this step. No new Tensor names enter. The [individual records](LaterExits.tsv) include generated helpers and direct users.

- **Three names leave with [`Patch.energy_le`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Tensor/Diagonal/PatchPolygon.lean#L300).** That proof bounds the potential of each strand by $N^2$ per bit and allows as many as $N^2$ strands. The new proof sums the load at the endpoints first, then applies the sharp bound on the cost of a bit.
- **Eleven leave with [`Patch.Quad.drop`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Tensor/Diagonal/PatchUncross.lean#L69).** The earlier proof passes to integers to show strict savings on either pair of sides. The identities $X-H=2bd$ and $X-V=2ac$ give the savings directly in natural numbers and keep the factor of two.

Across the project as a whole this step removes 41 declarations and adds 62. Comparing all the way back to the original price pair, **5,113 of the original 5,250 Tensor names remain**, together with two constructor eliminators. The [surviving dependencies](Retained.md) show exactly where they enter and which of the original ranked theorems remain.

### Check the records

The hosted audit of the price pair visited 93,291 declarations including the root. It found all 18 required names, none of the 46 excluded names and zero missing dependencies. Its import environment differs from the local check above. The wider walk from all 530 selected targets reached 44,070 project declarations and 136,916 external ones. It reported no missing or rejected dependencies and only the same three axioms.

The [receipt](EnergyReplay.json) records both the joined job and the [separate baseline](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/actions/runs/52391466416/job/162068551907). In a complete checkout, run [the checker](CheckEnergy.py) from this directory. The second command also verifies the original ZIP digests, graphs and logs against the published data. The [target-by-target audit](TargetUse.md) separates the dependencies of each statement from the additional ones used in its proof. These commands read the evidence. The [replay instructions](../../../verification/liu-cylinder/research/prime-orb/README.md) explain how to repeat the Lean checks.

```sh
python3 -I -B CheckEnergy.py
python3 -I -B CheckEnergy.py --archive orb-extras-1.zip --baseline-archive orb-check-1.zip
```
