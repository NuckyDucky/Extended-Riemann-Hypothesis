# What does the tensor argument have to prove?

Take four ordered letters. The prime cylinder gives a point for a match between the first and third letters **and** the second and fourth letters. Can a short list of counters that only communicate around the four edges reproduce this score?

The most useful formulation we found is [`BalancedCounts`](CylinderBalanced.lean). It says that, against any allowed list of counters, two collections of inputs can have all the following properties at once.

* They have the same size and have no input in common.
* Hide **any one** of the four sites. Every remaining triple occurs equally often in both collections.
* Every counter on the list reports exactly the same total on both collections.
* The cylinder reports different numbers of matches.

Lean proves that this assertion is **equivalent to the crossing obstruction** used in our ERH argument. This gives a precise replacement target. The [field implication](CylinderBridge.lean) goes from this counting assertion to the all-field ERH statement. The [proof of the assertion](CylinderCalibration.lean) still uses OpenAI’s compression argument through our published matrix theorem. The new results below isolate which cases we can already handle with the matrix tests. The existing [ERH proof](../../standalone/README.md) is unchanged.

## December 14 adversarial controls

[Determinant identity, 508 structured-family omission tests and five adversarial certificates](experiments/2026-12-14/README.md). These are a separate research extension; the existing finite export and field proof are unchanged.

[Support and cancellation: sharp positive comparison and leakage ledger](experiments/support-leakage/README.md). This isolates an exact exponential obstruction for nonnegative sums and a necessary cancellation-or-wrap inequality for mixed signs.

[Mixed digit cuts](experiments/mixed-cuts/README.md) establish a uniform exponential port-budget obstruction for bounded, commonly block-factorized terms, including global width allocations, mixed orientations, and signed/modular separation via the integer-kernel receiver. The unrestricted lists are still open.

## The smallest example

[Try the four-site experiment](https://nuckyducky.github.io/Extended-Riemann-Hypothesis/widgets/cylinder-crossing/). Hide a site, edit the four matrices and compare the score on each word.

Let each site have the letters 0 and 1. Put the eight strings of even parity in one collection and the eight of odd parity in the other. Each triple extends to exactly one string of each parity, whichever site is hidden. But a match has the form $abab$. Its number of ones is even. The four matches $0000,0101,1010,1111$ all land on the same side.

The totals are **4 and 0**. This particular pair works against every test of three sites. A four-site counter can single out $0000$, so the two collections must generally depend on the counters. The point of the longer argument is to retain that freedom.

The [exhaustive one-bit test](../../tools/test_widgets.mjs) loops over $2^{16}$ mask choices for each of the two orientations. For each product it checks all sixteen words against direct multiplication of the adjacent rows. In each orientation 32 choices match the cylinder totals of 4 and 0. None match every individual word. This enumeration concerns one product at one width.

## Where the matrix comes from

The [twelve-class matrix](../cylinder-channels/source/CylinderTwelve.lean) combines a residue test and an arithmetic-kind test. Its class-size factor is placed on one side of the product. After that normalization the [word matrices](../cylinder-channels/comparison/axis/collision/radix/phase/rooted/CylinderWire.lean) act like matrix units. The order of multiplication gives

$$
Y(a,b,c,d)=\mathrm{tr}(E_{ab}E_{dc})
=\mathbf{1}_{a=c}\mathbf{1}_{b=d}.
$$

We can encode any alphabet of size $N=2^w$ by distinct words. The matrix identity then gives the same $Y$ for every such encoding. The arithmetic labels supply equality. Nothing here requires a statistical independence assumption on primes.

A competing product chooses $u,v$ with $u+v\le w$. Each site sees one external letter and the two adjacent internal indices. In cyclic order the [contraction](../cylinder-channels/comparison/axis/collision/radix/phase/rooted/CylinderShop.lean) is

$$
T(a,b,c,d)=\sum_{i,k,x,y} A_a(i,y)B_b(i,x)C_c(k,x)D_d(k,y)
=\mathrm{tr}\big((B_b^{\mathsf{T}} A_a)(D_d^{\mathsf{T}} C_c)\big).
$$

The indices $i,k$ each have $2^u$ choices. The indices $x,y$ each have $2^v$ choices. When the four faces contain zeros and ones, $T$ counts compatible choices of the four hidden indices. [`loops_eq`](CylinderCollision.lean) proves this identification.

## The exact quantifiers

There must exist fixed natural numbers $C,D$ with $D>0$. **For every cutoff** there must be some width $w$ past it at which the conclusion holds for **every** list of at most $2^{\lfloor w/D\rfloor}$ ordinary products. Each product uses $u+v=w$, can choose a different split, and has four zero-one faces. At each input the multiplicity in either collection is bounded by $2^{Cw}$. The collections may depend on the whole list. Larger and larger examples with a changing $C$ or $D$ would leave this uniform requirement open.

### Why an integer test suffices

Subtract the two multiplicity functions to get $f$. The [integer test](CylinderRelation.lean) asks for

$$
|f(z)|\le N^C,\qquad \sum_z f(z)T_j(z)=0\quad\text{for every }j,
\qquad \sum_z f(z)Y(z)\ne 0.
$$

Taking the positive and negative parts recovers disjoint collections. The centered version also kills every function of any three sites, including the constant one.

The existing price argument permits real coefficients and a separate modular correction at each input. Write its proposed fit as

$$
\left|Y(z)-\sum_j b_jT_j(z)-Q k_z\right|\le Q^{-1},\qquad k_z\in\mathbb Z.
$$

Multiply by $f$ and sum. If $\sum_z |f(z)|<Q$, the discrepancy is an integer of absolute value less than one. It is zero. The surviving cylinder score would then be a multiple of $Q$ strictly between $-Q$ and $Q$, contradicting its nonzero value. There are $N^4$ inputs, so $Q>N^{C+4}$ suffices. [`detect` and `blocks`](CylinderSeparation.lean) implement this argument.

The reverse direction uses our [simultaneous residue theorem](../cylinder-channels/comparison/axis/collision/radix/phase/AxisResidue.lean). If every integer test of size $N^{2A+3}$ that kills the products also kills the target, it constructs dyadic coefficients at precision $N^{-A}$. This proves the equivalence in both directions after changing the fixed exponents.

## How the alternating construction works

Fix a list at width $w+1$. At each site, write a letter as a shorter word and one bit. [`split_table`](CylinderSplit.lean) proves that fixing all four outside bits reduces one product to a sum of four width-$w$ products. One of the two hidden directions has positive width. Remove its last bit on each of its two edges. Their four possible settings give the four summands.

For $r$ products the shorter problem therefore has at most $16\cdot4r=64r$ products. A **single** short witness $f$ has to kill all of them. Restore the four bits with the rule

$$
\widetilde f(z,\epsilon)=(-1)^{\epsilon_1+\epsilon_2+\epsilon_3+\epsilon_4} f(z).
$$

If a reading ignores any site, pair each input with the one obtained by flipping that bit. The contributions cancel. On the cylinder diagonal, $\epsilon_1=\epsilon_3$ and $\epsilon_2=\epsilon_4$. Four settings survive, all with positive sign. [`invisible` and `visible`](CylinderAlternating.lean) give the exact identities

$$
\sum \widetilde f L=0 \quad\text{for every three-site reading } L,
\qquad
\sum \widetilde f Y_{w+1}=4\sum fY_w.
$$

No entry grows in magnitude. [`room`](CylinderCentering.lean) checks that for $w\ge13D$ the extra factor 64 fits by replacing $D$ by $2D$. The case $w=0$ in the alternating identity gives the eight-versus-eight example above. The general construction turns an existing short witness into a centered one. It still needs the first witness.

## What the cylinder can already rule out

### Width alone

Testing both orientations on every dyadic subalphabet gives a separate inequality at each scale. The cheaper orientation can vary by product. For the $j$th split define

$$
L_j(s)=\min\{2^{2v_j+2w-s},2^{2u_j+s}\},\qquad 0\le s\le 2w.
$$

If $2\sum_j L_j(s)\le N^2$ anywhere, the [rectangle construction](CylinderRectangle.lean) produces a test with entries bounded by $N^6$. Each factor contributes less than $3N^2$ after summing over $s$. [`count`](CylinderScale.lean) and [`cylinder`](CylinderCases.lean) show that a fit with $Q>N^{10}$ needs $6r>2w+1$.

That bound grows linearly in the number of bits. We need a bound exponential in the number of bits. [`example_full` and `example_separates`](CylinderProfile.lean) give nonzero masks of every shape that pass every width inequality and miss the same crossed input.

### What a signed contrast buys

Pick two functions $g,h$ on the letters with values in $\{-1,0,1\}$ and $\sum_a g(a)h(a)\ne0$. Apply **the same functions** to every product. Form the two opposite faces

$$
A'_j=\sum_a g(a) A_{j,a},\qquad C'_j=\sum_c h(c) C_{j,c}.
$$

An input-independent part disappears when we take a difference of letters. Write $R_j=\mathrm{rank}_{\mathbb Q}(A'_j)\mathrm{rank}_{\mathbb Q}(C'_j)$. A fit with $Q>N^{22}$ requires

$$
2\sum_j R_j>N.
$$

In particular, if $R_j\le R$ for every product and $R>0$, then $r>N/(2R)$. This is exponential in $w$ for bounded $R$. At a single fixed letter the proof needs only $Q>N^{10}$. See [`contrast`](CylinderContrast.lean), [`products`](CylinderProducts.lean) and [`contrast_bound`](CylinderCore.lean).

To see why, keep the middle face $B_b$ free. Choose actual columns of $A'_j$ and actual rows of $C'_j$ forming rational bases. Their pairings with $B_b$ impose only $R_j$ linear equations on a signed function of $b$. [`select_basis`](CylinderRank.lean) and [`choose_entries`](CylinderSandwich.lean) show why vanishing on those pairs suffices. The basis coefficients are used only to propagate zero. They never enter the height bound. When the total number of equations is at most $N/2$, a [bounded pigeonhole argument](CylinderCut.lean) supplies a nonzero integer solution. A fourth letter where that solution is nonzero recovers the target.

There is also a joint test with any signed matrix $F$ on the first and third letters. The target reduces to $\mathrm{tr}(F)I$. Form one matrix with rows $b$ and columns $(j,d)$ by summing $F(a,c)T_j(a,b,c,d)$ over $a,c$. If $|F(a,c)|\le1$ and its trace is nonzero, a fit at $Q>N^{28}$ forces this matrix to have rational rank greater than $N/2$. [`project`](CylinderProjection.lean) also allows polynomially bounded entries.

### Why order matters

[`blind_matches`](CylinderBlind.lean) constructs a legal product at even width which always returns $\mathbf{1}_{b=d}$. It is perfect on every slice $a=c$. The ordered inputs $(a,b,a,b)$ and $(b,b,a,b)$ with $a\ne b$ give it the same score. The cylinder gives 1 and 0. Even after adding a permutation mask of each shape, the same two inputs expose the error. This is a concrete example of what is lost by looking only at the diagonal.

## What remains to replace

[Padding](CylinderPadding.lean) fills unused indices with zero. [Expanding the signs](CylinderBoolean.lean) replaces each product by at most sixteen indicator products. [Selecting independent columns](CylinderCounts.lean) discards redundancies without increasing any witness coefficient. [`collisions_iff`](CylinderCollision.lean) proves that the only remaining obligation is to find two bounded collections with different match counts and equal loop totals for the independent lists that pass all three tests in [`Dense`](CylinderCore.lean). Those lists can mix shapes, keep high rank under every signed contrast, and retain high joint rank. The smaller obligation does not require matching triple counts. The alternating construction recovers them afterward.

The published [`matrix_obstruction`](../cylinder-channels/comparison/axis/collision/radix/phase/recovery/RecoveryERH.lean) takes another route. Hypothetical fits straighten crossing wires inside a network. Separators let the construction encode the calculation by smaller local descriptions. Two compressions each cost at most $1/4$ modulo even integers. A host calculation is built to exceed a proposed description by exactly one at some input. An odd integer cannot be within $1/2$ of zero. The [longer guide](../cylinder-channels/comparison/axis/collision/radix/phase/ARGUMENTS.md) traces how this contradiction supplies a price for the arithmetic comparison.

The cylinder version needs to force a difference in **match counts** while keeping all the loop totals fixed. It does not have to reproduce the host calculation line by line. A direct construction for the remaining independent lists would replace this crossing argument. Other imported price, digit, tensor and analytic results still enter the field proof.

## Reproduce the checks

Use stock Lean 4.35.0 and Python 3.10 or later. Run these from the repository root. Both commands work offline.

```sh
python -I -B verification/cylinder-crossing/check.py
python -I -B verification/cylinder-crossing/check.py --field
```

The first command checks [the finite proof terms](finite.xz). It verifies the hashes, checks all 98 named theorem roots against the source audit list, reads the transitive axiom list and runs `leanchecker --from-export` in a fresh directory. The only theorem record in the OpenAI namespace is `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Crossing.Term.width`, the projection of the width condition on a term. The [table interface](../../vendor/openai-math/lean/OAI/NumberTheory/Transcendence/Tensor/Diagonal/PatchCrossing.lean) is OpenAI’s. The new finite development does not import the compression proof.

The second command checks both [field links](field.xz) by extending the unmodified [standalone ERH export](../../standalone/README.md). It checks the original proof bytes, the extension, and the absence of extra axioms before replaying the combined stream. Allow at least 2 GiB of temporary storage and several minutes. The two main theorem types are

```lean
FieldTarget.CylinderTest.erh_of_balanced
  (h : FieldTarget.CylinderTest.BalancedCounts) : ExtendedRiemannHypothesis.Statement
FieldTarget.CylinderTest.balanced_from_compression
  : FieldTarget.CylinderTest.BalancedCounts
```

The first shows exactly what a cylinder construction would supply. The second certifies the target using the existing compression proof. Composing them would reuse that proof.

For a fresh source build of the finite part, point the command below at an already built checkout of the [pinned Mathlib packages](../../lake-manifest.json).

```sh
python -I -B verification/cylinder-crossing/rebuild.py /path/to/.lake/packages
```

[`rebuild.py`](rebuild.py) uses a new directory and restricts Lean’s imports to that directory and the pinned Mathlib packages. It copies the four-site table interface, cylinder, Fourier and residue sources. It extracts the finite definitions and entry bound from `AxisTables`, writing out its product index, and extracts `Fit` and `Obstruction` from `RootedPrice`. It then compiles the finite modules with warnings as errors and replays a fresh export. Rebuilding the two field scripts from source uses the [larger field environment](../../standalone/README.md). Compile the finite modules against its original imports, then `CylinderBridge` and `CylinderCalibration` in that order.

### Credits

The crossing interface and compression argument are from [OpenAI math, pinned revision 0a7d702](https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Tensor/Diagonal). The cylinder matrix calculations, finite tests and reductions here use Lean and Mathlib. See the [project notices and credits](../../standalone/NOTICE.md) for upstream files and modifications.
